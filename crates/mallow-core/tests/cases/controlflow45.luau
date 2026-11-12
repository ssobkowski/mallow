-- Infinite loops whose body ends by jumping back to the header, and a `for`
-- loop that always returns nested in an infinite loop.

local function forever(c)
    while true do
        if c() then
            print("once")
            return
        end
        print("again")
    end
end

-- The `for` body returns, so it never leads back to the outer loop. The loop
-- range of the second call is empty, which runs the outer loop again.
local function returning_for(p, n)
    local k = 0
    while true do
        k += 1
        if k > 3 then
            return k
        end
        for i = 1, n do
            return p
        end
    end
end

local function after(count)
    local runs = 0
    return function()
        runs += 1
        return runs > count
    end
end

local callback = select(1, forever) -- black box
callback(after(2))
callback = select(1, returning_for)
print(callback(7, 1), callback(8, 0))
