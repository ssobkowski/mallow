-- Luau closes the captured `c` with a `CLOSEUPVALS` after the final `return`.
-- Nothing runs that instruction, and it falls through past the end of the
-- function.
local function make(a)
    if a then
        return 1
    else
        local c = 0
        c = 1
        return function()
            return c
        end
    end
end

local callback = select(1, make) -- black box
print(callback(true), callback(false)())
