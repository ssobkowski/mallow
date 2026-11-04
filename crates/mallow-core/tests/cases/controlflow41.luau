-- `for` loops whose body never reaches the loop instruction, and `for`
-- loops whose body starts with another loop.

local function first_key(t)
    for k in pairs(t) do
        return k
    end
    return "empty"
end

local function first_numeric(n)
    local seen = "none"
    for i = 1, n do
        seen = i
        break
    end
    return seen
end

local function first_value(t)
    local seen = 0
    for _, v in ipairs(t) do
        seen = v
        break
    end
    return seen
end

local function never(n)
    for i = n, 0 do
        return "ran"
    end
    return "skipped"
end

local function repeat_body(n)
    local c = 0
    for i = 1, n do
        repeat
            c += 1
        until c % 2 == 0
    end
    return c
end

local function while_body(t)
    local c = 0
    for _, v in ipairs(t) do
        while c < v do
            c += 1
        end
    end
    return c
end

local function lone_break(n)
    local c = 0
    while c < n do
        c += 1
        for i = 3, 9 do
            break
        end
    end
    return c
end

local function guarded_tail(n)
    local out = 0
    for i = 1, n do
        if i > 1 then
            break
        end
        local c = 0
        while c < 2 do
            c += 1
        end
        out += c
    end
    return out
end

-- On O2 Luau drops the inner loop and leaves an empty jump at the start
-- of the outer body, which the latch jumps past.
local function dropped_inner(t, a, b)
    for k in ipairs(t) do
        for i = 2, 4 do
            break
        end
        if a then
            for _ in pairs({}) do
            end
            if b then
                return k
            end
        end
    end
    return "none"
end

local callback = select(1, first_key) -- black box
print(callback({}), callback({ a = 1 }))
callback = select(1, first_numeric)
print(callback(0), callback(3))
callback = select(1, first_value)
print(callback({}), callback({ 7, 8 }))
callback = select(1, never)
print(callback(1), callback(-1))
callback = select(1, repeat_body)
print(callback(0), callback(3))
callback = select(1, while_body)
print(callback({}), callback({ 2, 5, 3 }))
callback = select(1, lone_break)
print(callback(0), callback(2))
callback = select(1, guarded_tail)
print(callback(0), callback(3))
callback = select(1, dropped_inner)
print(callback({ 1 }, true, true), callback({ 1 }, false, false))
