-- Post-test loops that leave through more than their exit test, and
-- infinite loops that look like `repeat` loops.

-- The inner loop's header leaves through a `return`, and its `until` exit is
-- the `until` test of the outer loop.
local function nested(a, b, c)
    local runs = 0
    repeat
        runs += 1
        if a(runs) then
            continue
        end
        repeat
            if b(runs) then
                return "returned", runs
            end
        until c(runs)
    until a(runs)
    return "done", runs
end

local function or_continue(m)
    local n = 0
    repeat
        n += 1
        if n == 2 then
            continue
        end
        print(n)
    until n >= 4 or -m < n * 2
    return n
end

-- The read of the captured `v` has to stay after the read of `g`, so the
-- second operand of the `until` needs statements that the `continue` skips.
g = 1
local function split_condition(n)
    local v = 0
    local bump = function()
        v += 1
    end
    local i = 0
    repeat
        i += 1
        if n < 100 then
            if i == 2 then
                bump()
                continue
            end
            print("inner", i)
        end
        print(i)
        if i == 9 then
            break
        end
    until i >= 6 or -n < v + g
    return i, v
end

-- The `continue` skips the exit test, so this loop has no `repeat` form.
local function skip_test(n)
    local i = 0
    while true do
        i += 1
        if i < 3 then
            continue
        end
        print(i)
        if i >= n then
            break
        end
    end
    return i
end

local function above(limit)
    return function(runs)
        return runs > limit
    end
end
local function never()
    return false
end

local callback = select(1, nested) -- black box
print(callback(above(2), never, above(0)))
print(callback(above(5), above(1), above(0)))
callback = select(1, or_continue)
print(callback(9), callback(-1))
callback = select(1, split_condition)
print(callback(-3), callback(200))
callback = select(1, skip_test)
print(callback(1), callback(4))
