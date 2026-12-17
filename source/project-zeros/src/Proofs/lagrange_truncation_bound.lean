module

public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.divided_difference_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.normalization_structure.truncation_lagrange_interpolation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem lagrange_interpolation_at_zero_returns_input {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : binomial_power_matrix (0 : R) Z = Z := by
  funext i
  simp only [binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem binomial_coefficient_is_unit_mod_prime_power {p : ℕ} (hp : p.Prime) (n : ℕ) {j k : ℕ} (hkj : k ≤ j) (h_nonneg_4 : j < p) :
    IsUnit ((j.choose k : ℕ) : ZMod (p ^ n)) := by
  rw [ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have hc : j.choose k ∣ j.factorial :=
    ⟨k.factorial * (j - k).factorial, by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkj]⟩
  have := (Nat.Prime.dvd_factorial hp).1 (hd.trans hc)
  omega

def truncation_add_monoid_hom (r k m : ℕ) (R : Type*) [CommRing R] : (Unit × Fin (r + 1) → R) →+ (Fin (m + 1) → R) :=
  AddMonoidHom.mk' (fun x => truncation_cone_approximation.comp_2 r k m (fun l => x ((), l))) (fun a b => by
    funext i
    simp only [truncation_cone_approximation.comp_2, Pi.add_apply]
    split_ifs <;> ring)

theorem truncation_hom_surjective_mod_prime_power {p : ℕ} (hp : p.Prime) (n : ℕ) {r k m : ℕ} (main_conjunction_third_group_holds : m + k = r) (hrp : r < p) :
    Function.Surjective (truncation_add_monoid_hom r k m (ZMod (p ^ n))) := by
  intro t
  let t' : Fin (r + 1) → ZMod (p ^ n) := fun j =>
    if h : k ≤ (j : ℕ) ∧ (j : ℕ) - k ≤ m then t ⟨(j : ℕ) - k, by omega⟩ else 0
  refine ⟨fun x => Ring.inverse (((x.2 : ℕ).choose k : ℕ) : ZMod (p ^ n)) * t' x.2, ?_⟩
  funext l
  have hl := l.isLt
  simp only [truncation_add_monoid_hom, AddMonoidHom.mk'_apply, truncation_cone_approximation.comp_2]
  rw [dif_pos (by omega : (l : ℕ) + k ≤ r)]
  rw [← mul_assoc, Ring.mul_inverse_cancel _ (binomial_coefficient_is_unit_mod_prime_power (j := (l : ℕ) + k) (k := k) hp n (by omega) (by omega)), one_mul]
  simp only [t']
  rw [dif_pos ⟨by first | omega | simp, by first | omega | (simp; omega)⟩]
  congr 1
  ext
  simp

theorem cone_bound_preserved_under_truncation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {n r m k : ℕ} (main_conjunction_third_group_holds : m + k = r) {P : Nat.Primes} [Fact (P : ℕ).Prime]
    (h7 : 7 ≤ (P : ℕ)) (h_aeval_in_p_2 : r < (P : ℕ)) {a : mono_data m} (ha : all_satisfy_predicate n a)
    {y : (product_finite_type → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ : ℝ}
    (h : approx_pair_shift_probabilistic_independence_bounds_2 δ (additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n a) y) :
    approx_pair_shift_probabilistic_independence_bounds_2 δ (build_cone_element_from_a (w := w) n (truncation_cone_approximation.index_shift_operator r k a) P) fun E => y fun o i => truncation_cone_approximation.comp_2 r k m (fun l => E o ((), l)) i := by
  unfold approx_pair_shift_probabilistic_independence_bounds_2 at h ⊢
  intro E E' h_mem_span_3
  have hP : (P : ℕ).Prime := P.prop
  obtain ⟨hE, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_mem_span_3
  let transformed_z : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+
      (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    AddMonoidHom.mk' (fun x => x.1 + x.2) (fun a b => by simp only [Prod.fst_add, Prod.snd_add]; abel)
  have h_exp_bound_35 : Function.Surjective transformed_z := fun x => ⟨(x, 0), by simp [transformed_z]⟩
  have hsum : uniform_random_variable (fun ω => E ω + E' ω) := uniform_random_variable.comp h_mem_span_3 (surjective_add_hom_is_measurable transformed_z h_exp_bound_35)
  let C_eps_plus_T_pow_plus_r2_term_plus_exp : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => f ((), i), invFun := fun g x => g x.2,
      left_inv := fun f => by funext x; rfl, right_inv := fun g => rfl }
  have key : ∀ F : product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n), uniform_random_variable F →
      build_cone_element_from_a (w := w) n (truncation_cone_approximation.index_shift_operator r k a) P F =
        additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n a (fun o => truncation_cone_approximation.comp_2 r k m (fun l => F o ((), l))) := by
    intro F hF
    have hF' : uniform_random_variable (fun o (i : Fin (r + 1)) => F o ((), i)) := indep_equiv_map hF C_eps_plus_T_pow_plus_r2_term_plus_exp
    have ht := truncation_cone_approximation.divided_difference_reindex (w.sys P h7) h_aeval_in_p_2 main_conjunction_third_group_holds ha hF' 0
    simp only [cone_with_integer_shift, Int.cast_zero, lagrange_interpolation_at_zero_returns_input] at ht
    rw [build_cone_element_from_a, dif_pos h7]
    exact ht
  have e1 : build_cone_element_from_a (w := w) n (truncation_cone_approximation.index_shift_operator r k a) P (fun ω => E ω + E' ω) =
      additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n a (fun o => truncation_cone_approximation.comp_2 r k m (fun l => E o ((), l)) +
        truncation_cone_approximation.comp_2 r k m (fun l => E' o ((), l))) := by
    rw [key _ hsum]
    congr 1
    funext o
    exact map_add (truncation_add_monoid_hom r k m (ZMod ((P : ℕ) ^ n))) (E o) (E' o)
  rw [e1, key _ hE]
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair (fun o => truncation_cone_approximation.comp_2 r k m (fun l => E o ((), l)))
      (fun o => truncation_cone_approximation.comp_2 r k m (fun l => E' o ((), l)))) := by
    have hs := truncation_hom_surjective_mod_prime_power hP n main_conjunction_third_group_holds h_aeval_in_p_2
    have := uniform_random_variable.comp h_mem_span_3 (surjective_add_hom_is_measurable ((truncation_add_monoid_hom r k m (ZMod ((P : ℕ) ^ n))).prodMap
      (truncation_add_monoid_hom r k m (ZMod ((P : ℕ) ^ n)))) (by rw [AddMonoidHom.coe_prodMap]; exact hs.prodMap hs))
    exact this
  exact h _ _ h_lift_preserves_pair

end spectral_character_approximation.normalization_structure.truncation_lagrange_interpolation
