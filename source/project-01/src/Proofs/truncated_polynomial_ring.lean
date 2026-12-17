module
public import Proofs.artin_schreier_lifting

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

@[ext]
private structure truncated_polynomial_pair_structure (p : ℕ) {K : Type} [CommRing K] (ε : K) where
  fst : K
  snd : K

namespace truncated_polynomial_pair_structure

variable {p : ℕ} {K : Type} [CommRing K] {ε : K}

private instance : Zero (truncated_polynomial_pair_structure p ε) := ⟨⟨0, 0⟩⟩

private instance : One (truncated_polynomial_pair_structure p ε) := ⟨⟨1, 0⟩⟩

private instance : Add (truncated_polynomial_pair_structure p ε) :=
  ⟨fun v w => ⟨v.fst + w.fst, v.snd + w.snd - ε * conjugate_operator p v.fst w.fst⟩⟩

private instance : Neg (truncated_polynomial_pair_structure p ε) :=
  ⟨fun v => ⟨-v.fst, -v.snd + ε * conjugate_operator p v.fst (-v.fst)⟩⟩

private instance : Mul (truncated_polynomial_pair_structure p ε) :=
  ⟨fun v w => ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩⟩

private theorem zero_eq_pair_zero_zero : (0 : truncated_polynomial_pair_structure p ε) = ⟨0, 0⟩ := rfl

private theorem one_eq_pair_one_zero : (1 : truncated_polynomial_pair_structure p ε) = ⟨1, 0⟩ := rfl

private theorem add_eq_pair_formula (v w : truncated_polynomial_pair_structure p ε) :
    v + w = ⟨v.fst + w.fst, v.snd + w.snd - ε * conjugate_operator p v.fst w.fst⟩ := rfl

private theorem neg_eq_pair_formula (v : truncated_polynomial_pair_structure p ε) :
    -v = ⟨-v.fst, -v.snd + ε * conjugate_operator p v.fst (-v.fst)⟩ := rfl

private theorem mul_eq_pair_formula (v w : truncated_polynomial_pair_structure p ε) :
    v * w = ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩ := rfl

private abbrev comm_ring_instance [hp : Fact p.Prime] [CharP K p] (h : artin_schreier_axioms_prop) :
    CommRing (truncated_polynomial_pair_structure p ε) :=
  CommRing.ofMinimalAxioms
    (fun u v w => by
      ext
      · simp only [add_eq_pair_formula]; ring
      · simp only [add_eq_pair_formula]
        linear_combination (-ε) * (h p hp.out K u.fst v.fst w.fst).2.1)
    (fun v => by ext <;> simp [zero_eq_pair_zero_zero, add_eq_pair_formula, artin_hasse_zero_left])
    (fun v => by
      ext
      · simp [neg_eq_pair_formula, add_eq_pair_formula, zero_eq_pair_zero_zero]
      · simp only [neg_eq_pair_formula, add_eq_pair_formula, zero_eq_pair_zero_zero]
        rw [(h p hp.out K (-v.fst) v.fst 0).1]; ring)
    (fun u v w => by ext <;> simp only [mul_eq_pair_formula] <;> ring)
    (fun v w => by ext <;> simp only [mul_eq_pair_formula] <;> ring)
    (fun v => by ext <;> simp [one_eq_pair_one_zero, mul_eq_pair_formula])
    (fun u v w => by
      ext
      · simp only [add_eq_pair_formula, mul_eq_pair_formula]; ring
      · simp only [add_eq_pair_formula, mul_eq_pair_formula]
        rw [add_pow_char, (h p hp.out K v.fst w.fst u.fst).2.2]; ring)

end truncated_polynomial_pair_structure

theorem main_result_placeholder_trivial : axioms_imply_main_property := by
  intro h p _ K _ _ ε
  let := truncated_polynomial_pair_structure.comm_ring_instance (ε := ε) h
  refine ⟨truncated_polynomial_pair_structure p ε, inferInstance,
    { toFun := truncated_polynomial_pair_structure.fst, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }, truncated_polynomial_pair_structure.snd, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun v w hvw => truncated_polynomial_pair_structure.ext (congrArg Prod.fst hvw) (congrArg Prod.snd hvw),
    fun x => ⟨⟨x.1, x.2⟩, rfl⟩⟩

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
