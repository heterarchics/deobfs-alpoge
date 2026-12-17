module
public import Proofs.wronskian_valuation_extension

public section

noncomputable section

namespace bounded_height_framework_2.distance_completeness

namespace adic_completion_derivation

variable {R : Type} [CommRing R] (I : Ideal R) (d : Derivation ℤ R R)

theorem mem_smul_top_iff_mem_pow (n : ℕ) (a : R) :
    a ∈ (I ^ n • ⊤ : Submodule R R) ↔ a ∈ I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem derivation_pow_succ_mem (n : ℕ) : ∀ a ∈ I ^ (n + 1), d a ∈ I ^ n := by
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ hx) ?_
      rw [pow_succ, mul_comm y]
      exact Ideal.mul_mem_mul (ih x hx) hy
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

theorem derivation_quotient_well_defined_adic_completion_derivation {n : ℕ} {a b : R}
    (h : (Submodule.Quotient.mk a : R ⧸ (I ^ (n + 1) • ⊤ : Submodule R R)) = Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk (d a) : R ⧸ (I ^ n • ⊤ : Submodule R R)) = Submodule.Quotient.mk (d b) := by
  rw [Submodule.Quotient.eq, mem_smul_top_iff_mem_pow] at h ⊢
  rw [← map_sub]
  exact derivation_pow_succ_mem I d n _ h

def dual_lift_to_int {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) : R :=
  (Submodule.Quotient.mk_surjective _ q).choose

theorem quotient_preimage_mk_eq {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) :
    Submodule.Quotient.mk (dual_lift_to_int I q) = q :=
  (Submodule.Quotient.mk_surjective _ q).choose_spec

def step_three (x : AdicCompletion I R) (n : ℕ) : R ⧸ (I ^ n • ⊤ : Submodule R R) :=
  Submodule.Quotient.mk (d (dual_lift_to_int I (x.val (n + 1))))

theorem eq_sSup_level_set (x : AdicCompletion I R) (n : ℕ) (a : R) (ha : Submodule.Quotient.mk a = x.val (n + 1)) :
    step_three I d x n = Submodule.Quotient.mk (d a) :=
  derivation_quotient_well_defined_adic_completion_derivation I d ((quotient_preimage_mk_eq I _).trans ha.symm)

theorem adic_completion_derivation_compatible (x : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) :
    AdicCompletion.transitionMap I R hmn (step_three I d x n) = step_three I d x m := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  rw [eq_sSup_level_set I d x n a ha, eq_sSup_level_set I d x m a ?_]
  · rfl
  · rw [← x.2 (Nat.succ_le_succ hmn), ← ha]
    rfl

def embedding_difference_extension (x : AdicCompletion I R) : AdicCompletion I R :=
  ⟨step_three I d x, fun hmn => adic_completion_derivation_compatible I d x hmn⟩

theorem adic_completion_val_at_n (x : AdicCompletion I R) (n : ℕ) (a : R)
    (ha : Submodule.Quotient.mk a = x.val (n + 1)) : x.val n = Submodule.Quotient.mk a := by
  rw [← x.2 (Nat.le_succ n), ← ha]
  rfl

theorem adic_completion_derivation_additive (x y : AdicCompletion I R) : embedding_difference_extension I d (x + y) = embedding_difference_extension I d x + embedding_difference_extension I d y := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show step_three I d (x + y) n = step_three I d x n + step_three I d y n
  rw [eq_sSup_level_set I d (x + y) n (a + b) ?_, eq_sSup_level_set I d x n a ha, eq_sSup_level_set I d y n b hb, map_add,
    Submodule.Quotient.mk_add]
  rw [Submodule.Quotient.mk_add, ha, hb]
  rfl

theorem adic_completion_derivation_leibniz (x y : AdicCompletion I R) :
    embedding_difference_extension I d (x * y) = x • embedding_difference_extension I d y + y • embedding_difference_extension I d x := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show step_three I d (x * y) n = x.val n * step_three I d y n + y.val n * step_three I d x n
  rw [eq_sSup_level_set I d (x * y) n (a * b) ?_, eq_sSup_level_set I d x n a ha, eq_sSup_level_set I d y n b hb,
    adic_completion_val_at_n I x n a ha, adic_completion_val_at_n I y n b hb, Derivation.leibniz]
  · rfl
  · rw [AdicCompletion.val_mul, ← ha, ← hb]
    rfl

def derivation : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R) :=
  Derivation.mk' (AddMonoidHom.mk' (embedding_difference_extension I d) (adic_completion_derivation_additive I d)).toIntLinearMap (adic_completion_derivation_leibniz I d)

theorem adic_completion_derivation_algebra_map (a : R) :
    derivation I d (algebraMap R _ a) = algebraMap R _ (d a) := by
  refine AdicCompletion.ext fun n => ?_
  show step_three I d (algebraMap R _ a) n = _
  rw [eq_sSup_level_set I d _ n a rfl]
  rfl

end adic_completion_derivation

theorem main_theorem_valuation_wronskian_derivation_main : adic_completion_derivation := by
  intro R _ I d
  exact ⟨adic_completion_derivation.derivation I d, adic_completion_derivation.adic_completion_derivation_algebra_map I d⟩

end bounded_height_framework_2.distance_completeness
