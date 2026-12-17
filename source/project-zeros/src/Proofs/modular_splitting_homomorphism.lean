module
public import Proofs.theta_element_zmod_lift
public import Proofs.reduction_modulo_prime_power
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.modular_splitting_homomorphism
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

def family_split_equiv {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) :
    H × f.ker ≃ G where
  toFun p := Function.surjInv hf p.1 + p.2
  invFun g := (f g, ⟨g - Function.surjInv hf (f g), by
    rw [AddMonoidHom.mem_ker, map_sub, Function.surjInv_eq hf, sub_self]⟩)
  left_inv p := by
    have hk : f p.2 = 0 := p.2.2
    have h1 : f (Function.surjInv hf p.1 + p.2) = p.1 := by
      rw [map_add, Function.surjInv_eq hf, hk, add_zero]
    ext
    · exact h1
    · simp only [h1, add_sub_cancel_left]
  right_inv g := by simp

theorem surjective_splitting_fst {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Surjective f) (a : H) (r : f.ker) : f (family_split_equiv f hf (a, r)) = a := by
  have hk : f r = 0 := r.2
  change f (Function.surjInv hf a + r) = a
  rw [map_add, Function.surjInv_eq hf, hk, add_zero]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrix_group_hom_action (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n c₁ : ℕ) :
    vec_mod_q w.D (c₁ * (P : ℕ) ^ (n + 1)) →+ ZMod ((P : ℕ) ^ (n + 1)) where
  toFun x := ∑ j, ZMod.castHom (dvd_mul_left _ _) (ZMod ((P : ℕ) ^ (n + 1))) (x j) *
    w.ring_hom_map P hP (n + 1) (w.basis_poly_term β j)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem modular_lift_homomorphism_formula (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n c₁ : ℕ) [NeZero c₁]
    (x : vec_mod_q w.D (c₁ * (P : ℕ) ^ (n + 1))) :
    matrix_group_hom_action w β hP n c₁ x = w.sieve_map_definition P (n + 1) (lift_vec_to_O (w.basis_poly_term β) x) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  rw [w.sieve_map_unfold hP]
  simp only [matrix_group_hom_action, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lift_vec_to_O, map_sum, map_zsmul, zsmul_eq_mul,
    Int.cast_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]

theorem matrix_hom_surjective_det_one (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n c₁ : ℕ)
    [NeZero c₁] : Function.Surjective (matrix_group_hom_action w β hP n c₁) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  intro a
  set t : 𝓞 L := ((a.val : ℕ) : 𝓞 L)
  set x := basis_repr_to_zmod (w.basis_poly_term β) (c₁ * (P : ℕ) ^ (n + 1)) t
  refine ⟨x, ?_⟩
  have h0 : basis_repr_to_zmod (w.basis_poly_term β) (c₁ * (P : ℕ) ^ (n + 1)) (t - lift_vec_to_O (w.basis_poly_term β) x) = 0 := by
    have := map_sub (encode_add_monoid_hom (w.basis_poly_term β) (c₁ * (P : ℕ) ^ (n + 1))) t (lift_vec_to_O (w.basis_poly_term β) x)
    rw [encode_hom_coe_apply, encode_hom_coe_apply, encode_hom_coe_apply, coeff_reduction_divisor] at this
    rw [this, sub_self]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 ((coeff_eq_zero_iff_dvd _ _ _).1 h0)
  have hQ : w.sieve_map_definition P (n + 1) (((c₁ * (P : ℕ) ^ (n + 1) : ℕ)) : 𝓞 L) = 0 := by
    rw [w.reduction_of_nat_cast hP, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have ht : w.sieve_map_definition P (n + 1) t = a := by
    rw [w.reduction_of_nat_cast hP, ZMod.natCast_zmod_val]
  have hd : w.sieve_map_definition P (n + 1) (t - lift_vec_to_O (w.basis_poly_term β) x) = 0 := by
    rw [← hs, w.reduction_multiplicative_field_sieve_construction hP, hQ, mul_zero]
  rw [modular_lift_homomorphism_formula, ← ht]
  rw [map_sub, sub_eq_zero] at hd
  exact hd.symm

theorem decompose_finsupp_low_high (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n c₁ : ℕ) [NeZero c₁] :
    ∃ (ρ' : Type) (_ : Fintype ρ') (_ : DecidableEq ρ') (_ : Nonempty ρ')
      (eigenvalue_2_decomposition_partial : ZMod ((P : ℕ) ^ (n + 1)) × ρ' ≃ vec_mod_q w.D (c₁ * (P : ℕ) ^ (n + 1))),
      ∀ a r, w.sieve_map_definition P (n + 1) (lift_vec_to_O (w.basis_poly_term β) (eigenvalue_2_decomposition_partial (a, r))) = a := by
  classical
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  refine ⟨(matrix_group_hom_action w β hP n c₁).ker, inferInstance, inferInstance, ⟨0⟩,
    family_split_equiv _ (matrix_hom_surjective_det_one w β hP n c₁), fun a r => ?_⟩
  rw [← modular_lift_homomorphism_formula w β hP n c₁]
  exact surjective_splitting_fst _ _ a r

end additive_combinatorics_sieve.Field.field_galois_approximation.modular_splitting_homomorphism
