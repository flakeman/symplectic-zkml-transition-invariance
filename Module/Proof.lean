import Lean

namespace SymplecticZKML

structure TangentVec where
  dq : Int
  dp : Int

structure ShearProof where
  coeff : Int
  bound : Int

def applyShear (s : ShearProof) (v : TangentVec) : TangentVec :=
  { dq := v.dq, dp := v.dp + s.coeff * v.dq }

def applyChain : List ShearProof → TangentVec → TangentVec
  | [], v => v
  | s :: ss, v => applyChain ss (applyShear s v)

def omega (u v : TangentVec) : Int :=
  u.dq * v.dp - u.dp * v.dq

theorem shear_preserves_omega (s : ShearProof) (u v : TangentVec) :
    omega (applyShear s u) (applyShear s v) = omega u v := by
  have hcross : u.dq * (s.coeff * v.dq) = s.coeff * u.dq * v.dq := by
    rw [← Int.mul_assoc, Int.mul_comm u.dq s.coeff]
  simp only [omega, applyShear, Int.mul_add, Int.add_mul]
  rw [hcross]
  omega

theorem chain_preserves_omega (ss : List ShearProof) (u v : TangentVec) :
    omega (applyChain ss u) (applyChain ss v) = omega u v := by
  induction ss generalizing u v with
  | nil => rfl
  | cons s rest ih =>
    simp only [applyChain]
    rw [ih (applyShear s u) (applyShear s v)]
    exact shear_preserves_omega s u v

end SymplecticZKML
