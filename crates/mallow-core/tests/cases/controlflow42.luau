-- Branches whose edge skips the code that follows a nested `if`. These
-- come from `and`/`or` values whose short circuit jumps straight to the
-- shared return.

local a, b, c, d = 1, 2, 3, 4
local n = nil

-- On O1 Luau gives `7` its own return, and the `c` edge jumps to the
-- return of the outer `if`.
local function nested_value()
    return if a ~= b then (b >= a and c or 7) else d
end

local function skipped_default(x, y)
    return (if a >= x then y else a) > y + a and (a > x and 1 or n) or 2
end

local function both_defaults(k, v)
    local x = k < c + 2 and (v < 8 and 799 or n) or (v <= k and n or 476)
    return x
end

-- The edge of `c > 0 and c` goes straight to the `until` test.
local function until_value()
    local c = 0
    repeat
        c += 1
        local v = if c > 9 then 1 else 2
        local function f()
            return v
        end
    until c >= 3 or (c > 0 and c or 9) > 5
    return c
end

-- The `elseif` test jumps past the shared `return` to the code after the `if`.
local function separator(sep, nextByte)
    local result = "date"
    if sep == 84 or sep == 116 then
        result ..= "+"
    elseif sep == 32 and (nextByte >= 48 and nextByte <= 57) then
        result ..= " "
    else
        return result
    end
    result ..= "T"
    return result
end

local callback = select(1, nested_value) -- black box
local first = callback()
b = 0
local second = callback()
b = 1
print(first, second, callback())
callback = select(1, skipped_default)
print(callback(0, 0), callback(2, -1), callback(5, 5))
n = 7
print(callback(0, 0), callback(2, -1), callback(5, 5))
callback = select(1, both_defaults)
n = nil
print(callback(0, 1), callback(0, 9), callback(9, 1), callback(9, 20))
n = false
print(callback(0, 9), callback(9, 1))
callback = select(1, until_value)
print(callback())
callback = select(1, separator)
print(callback(84, 0), callback(32, 50), callback(32, 10), callback(1, 50))
