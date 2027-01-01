import Tests.Support

namespace Saniwa.Model

def secondsImpl : Int := 30

@[implemented_by secondsImpl] opaque seconds : Int

end Saniwa.Model

load_model "../Models/Regression/ConstantNamedLikeBuiltin.lean"

#guard Subject.constantOnly 0 == 30
#guard Subject.callOnly ⟨600⟩ == 600
#guard Subject.constantAndCall ⟨600⟩ == 630
