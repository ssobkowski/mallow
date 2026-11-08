-- Infinite loops whose exit no condition names: a `return` inside the body,
-- a `break` that lands on an enclosing loop, and shared code after the loop.

local function early_return(a, x)
    local n = 0
    repeat
        local v = if a > 5 then 10 else 2
        n += v
        if n > x then
            return "early"
        end
    until n > 20
    print("after", n)
    return n
end

-- On O1 and O2 the inner loop leaves to the latch of the `for` loop and
-- to a `return`. Only the latch is its exit.
local function return_or_latch(p)
    local runs = 0
    for i = 1, 6 do
        local c = 0
        while true do
            c += 1
            if c > 1 then
                break
            end
            if p then
                return "returned"
            end
        end
        runs += 1
    end
    return runs
end

local function outer_header(n)
    local outer = 0
    local total = 0
    while true do
        outer += 1
        if outer > 3 then
            break
        end
        local c = 0
        repeat
            c += 1
            total += 1
        until c >= 3 or n >= outer
    end
    return total
end

local function for_in_while(n)
    local c = 0
    while c < 3 do
        c += 1
        for i = 1, 4 do
            local d = 0
            repeat
                d += 1
            until d >= 5 or (d > n and n or c) < 2
            break
        end
        print(c)
    end
    return c
end

-- The captured local makes Luau close its upvalue on the way out of the
-- loop, and only the `until` exit passes through that block.
local function closed_exit(n)
    local fns = {}
    local c = 0
    repeat
        c += 1
        local v = c
        fns[#fns + 1] = function()
            return v
        end
        if c == n then
            break
        elseif c > 10 then
            break
        end
    until c >= 5
    return #fns, fns[1]()
end

local function only_returns(t)
    local i = 0
    while true do
        i += 1
        if t[i] == nil then
            return "end", i
        end
        if t[i] < 0 then
            return "negative", i
        end
    end
end

-- On O2 Luau inlines `first`, so its `return` jumps into code that the path
-- after its loop shares.
local n = select("#", ...)
local function inlined()
    local function first(limit)
        for i = 1, math.min(limit, 7), 0.5 do
            return i + 1
        end
    end
    local c = 0
    for i = 1, math.min(first(n + 3) or 0, 5), 1.5 do
        c += 1
    end
    return c
end

local callback = select(1, early_return) -- black box
print(callback(1, 100), callback(7, 15))
callback = select(1, return_or_latch)
print(callback(false), callback(true))
callback = select(1, outer_header)
print(callback(0), callback(2))
callback = select(1, for_in_while)
print(callback(1), callback(9))
callback = select(1, closed_exit)
print(callback(2), callback(20))
callback = select(1, only_returns)
print(callback({ 1, 2 }), callback({ 1, -2 }))
callback = select(1, inlined)
print(callback())
