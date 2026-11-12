-- In a `repeat` loop, a `continue` jumps over the `CLOSEUPVALS` at the end of
-- the body. The cell of a captured local is then still open at the `until`
-- test on one path and closed on another.

local function skip_close(n, take)
    local i = 0
    repeat
        i += 1
        if i == 2 then
            continue
        end
        local v = i
        if i == n then
            v = v * 10
            local function get()
                return v
            end
            take(get)
            continue
        end
        print("tail", v)
    until i >= 4
    return i
end

-- The register of `a` is closed and then holds `b`. The cell of `b` is open
-- on one path only, so it has to open before the branch for the closure to see
-- the write after the join.
local function reuse(flag)
    do
        local a = 1
        local function bump_a()
            a += 1
        end
        bump_a()
        print(a)
    end
    local b = 2
    local get
    if flag then
        get = function()
            return b
        end
    end
    b = 7
    return get and get()
end

local callback = select(1, skip_close) -- black box
print(callback(3, function(get)
    print("got", get())
end))
callback = select(1, reuse)
print(callback(true), callback(false))
