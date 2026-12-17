module
public import Proofs.iterated_derivation_integrality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

namespace growth_function_hypothesis

section approximation_condition_weighted_triple_approximation
variable {F : Type} [Field F] [NumberField F]

theorem height_nonneg_height_reduction_main_theorem (c : F) : 0 ≤ ht c :=
  div_nonneg (Height.zero_le_logHeight₁ c) (Nat.cast_nonneg _)

theorem poly_height_nonneg_iterate_growth_and_height_nonneg (P : F[X][X]) : 0 ≤ max_coeff_nat_abs P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _

end approximation_condition_weighted_triple_approximation

section Model
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def substitution_transform (N : ℕ) (e : F) (r : F[X]) : F[X] :=
  ∑ k ∈ Finset.range (r.natDegree + 1), C (r.coeff k) * (C e * X + 1) ^ k * X ^ (N - k)

theorem substitution_transform_eval {t x : K} {e : F} (hx : t * x = algebraMap F K e * t + 1) {N : ℕ}
    {r : F[X]} (hr : r.natDegree ≤ N) : aeval t (substitution_transform N e r) = t ^ N * aeval x r := by
  rw [aeval_eq_sum_range (p := r) x, Finset.mul_sum]
  simp only [substitution_transform, map_sum, map_mul, map_pow, map_add, aeval_C, aeval_X, map_one]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left, ← hx, Algebra.smul_def, pow_add, mul_pow]
  ring

def monic_lift_polynomial_substitution_height (P₀ : F[X][X]) (g : ℕ) (e : F) : F[X][X] :=
  X ^ P₀.natDegree + ∑ i ∈ Finset.range P₀.natDegree,
    C (substitution_transform (g * (P₀.natDegree - i)) e
      (P₀.coeff i * P₀.leadingCoeff ^ (P₀.natDegree - 1 - i))) * X ^ i

theorem monic_lift_properties (P₀ : F[X][X]) (g : ℕ) (e : F) :
    (monic_lift_polynomial_substitution_height P₀ g e).Monic ∧ (monic_lift_polynomial_substitution_height P₀ g e).natDegree = P₀.natDegree := by
  have hlt : (∑ i ∈ Finset.range P₀.natDegree, C (substitution_transform (g * (P₀.natDegree - i)) e
      (P₀.coeff i * P₀.leadingCoeff ^ (P₀.natDegree - 1 - i))) * X ^ i).degree <
      (P₀.natDegree : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.mp hi)
  have hm : (monic_lift_polynomial_substitution_height P₀ g e).Monic := monic_X_pow_add (by simpa using hlt)
  refine ⟨hm, ?_⟩
  unfold monic_lift_polynomial_substitution_height
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using hlt), natDegree_X_pow]

theorem lift_coeff_degree_bound (P₀ : F[X][X]) {g : ℕ} (total_coeff_degree : bounded_bivariate_polynomial P₀ g) {i : ℕ}
    (hi : i < P₀.natDegree) :
    (P₀.coeff i * P₀.leadingCoeff ^ (P₀.natDegree - 1 - i)).natDegree ≤ g * (P₀.natDegree - i) := by
  have h1 : (P₀.leadingCoeff ^ (P₀.natDegree - 1 - i)).natDegree ≤ (P₀.natDegree - 1 - i) * g :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (total_coeff_degree.2 _))
  have h2 : P₀.natDegree - i = (P₀.natDegree - 1 - i) + 1 := by omega
  refine natDegree_mul_le.trans ?_
  rw [h2]
  nlinarith [total_coeff_degree.2 i]

theorem power_split_identity {R : Type} [CommRing R] (t a : R) {g n i : ℕ} (hi : i < n) :
    t ^ (g * n) * a ^ (n - 1) = t ^ (g * (n - i)) * a ^ (n - 1 - i) * (t ^ g) ^ i * a ^ i := by
  obtain ⟨j, rfl⟩ : ∃ j, n = i + 1 + j := ⟨n - i - 1, by omega⟩
  rw [show i + 1 + j - 1 - i = j by omega, show i + 1 + j - i = j + 1 by omega,
    show i + 1 + j - 1 = i + j by omega, ← pow_mul]
  ring

theorem submodule_unit_pow_top {R : Type} [CommRing R] (t a y : R) {g n : ℕ} (hn : 0 < n) :
    (a * y * t ^ g) ^ n = t ^ (g * n) * a ^ (n - 1) * (a * y ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [show 0 + m + 1 - 1 = m by omega, pow_mul]
  ring

theorem root_transfer {t x y₀ : K} {e : F} (hx : t * x = algebraMap F K e * t + 1)
    {P₀ : F[X][X]} {g : ℕ} (total_coeff_degree : bounded_bivariate_polynomial P₀ g) (hn : 0 < P₀.natDegree)
    (bounded_integral_power_and_root : P₀.eval₂ (aeval x : F[X] →ₐ[F] K).toRingHom y₀ = 0) :
    (monic_lift_polynomial_substitution_height P₀ g e).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom
      (aeval x P₀.leadingCoeff * y₀ * t ^ g) = 0 := by
  have key : (monic_lift_polynomial_substitution_height P₀ g e).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom
      (aeval x P₀.leadingCoeff * y₀ * t ^ g) = t ^ (g * P₀.natDegree) *
        aeval x P₀.leadingCoeff ^ (P₀.natDegree - 1) *
          P₀.eval₂ (aeval x : F[X] →ₐ[F] K).toRingHom y₀ := by
    rw [eval₂_eq_sum_range (p := P₀), Finset.sum_range_succ, mul_add, add_comm]
    simp only [monic_lift_polynomial_substitution_height, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_natDegree]
    congr 1
    · exact submodule_unit_pow_top _ _ _ hn
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [substitution_transform_eval hx (lift_coeff_degree_bound P₀ total_coeff_degree hi'), map_mul, map_pow,
        power_split_identity t (aeval x P₀.leadingCoeff) (g := g) hi']
      ring
  rw [key, bounded_integral_power_and_root, mul_zero]

theorem inverse_relation_rewrite {t t₀ : K} {e : F} (ht : t * (t₀ - algebraMap F K e) = 1) :
    t * t₀ = algebraMap F K e * t + 1 := by
  linear_combination ht

theorem field_equality_from_inverse {t t₀ : K} {e : F} (ht : t * (t₀ - algebraMap F K e) = 1) :
    F⟮t⟯ = F⟮t₀⟯ := by
  have height_of_finite_family_nonneg : t ≠ 0 := left_ne_zero_of_mul_eq_one ht
  have h₀ : t₀ = algebraMap F K e + t⁻¹ := by
    field_simp
    linear_combination ht
  have h₁ : t = (t₀ - algebraMap F K e)⁻¹ := (eq_inv_of_mul_eq_one_left ht)
  apply le_antisymm
  · rw [adjoin_simple_le_iff, h₁]
    exact inv_mem (sub_mem (mem_adjoin_simple_self F t₀) (IntermediateField.algebraMap_mem _ e))
  · rw [adjoin_simple_le_iff, h₀]
    exact add_mem (IntermediateField.algebraMap_mem _ e) (inv_mem (mem_adjoin_simple_self F t))

theorem root_pair_transfer {P₀ : F[X][X]} {t₀ y₀ t : K} {g : ℕ} {e : F}
    (hP₀ : entropy_axioms_full P₀ t₀ y₀) (total_coeff_degree : bounded_bivariate_polynomial P₀ g) (ht : t * (t₀ - algebraMap F K e) = 1) :
    entropy_axioms_full (monic_lift_polynomial_substitution_height P₀ g e) t (aeval t₀ P₀.leadingCoeff * y₀ * t ^ g) := by
  have height_of_finite_family_nonneg : t ≠ 0 := left_ne_zero_of_mul_eq_one ht
  have hadj := field_equality_from_inverse ht
  have hP0 : P₀ ≠ 0 := fun h => by simpa [h] using hP₀.natDegree_pos
  have hα : aeval t₀ P₀.leadingCoeff ≠ 0 := fun h =>
    hP₀.transcendental ⟨_, leadingCoeff_ne_zero.mpr hP0, h⟩
  obtain ⟨-, h_degree_eq_4⟩ := monic_lift_properties P₀ g e
  refine ⟨fun h => hP₀.transcendental ?_, ?_,
    root_transfer (inverse_relation_rewrite ht) total_coeff_degree hP₀.natDegree_pos hP₀.root,
    h_degree_eq_4 ▸ hP₀.natDegree_pos, ?_⟩
  · have h₀ : t₀ = algebraMap F K e + t⁻¹ := by
      field_simp
      linear_combination ht
    rw [h₀]
    exact (isIntegral_algebraMap.add h.inv.isIntegral).isAlgebraic
  · rw [eq_top_iff, ← hP₀.adjoin_eq, adjoin_le_iff]
    have hsub : F⟮t⟯ ≤ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      adjoin_simple_le_iff.mpr (subset_adjoin F _ (by simp))
    have ht₀ : t₀ ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      hsub (hadj ▸ mem_adjoin_simple_self F t₀)
    have hy : aeval t₀ P₀.leadingCoeff * y₀ * t ^ g ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      subset_adjoin F _ (by simp)
    have hα' : aeval t₀ P₀.leadingCoeff ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ :=
      hsub (hadj ▸ algebra_adjoin_le_adjoin F {t₀} (aeval_mem_adjoin_singleton F t₀))
    have htm : t ∈ F⟮t, aeval t₀ P₀.leadingCoeff * y₀ * t ^ g⟯ := subset_adjoin F _ (by simp)
    rintro z (rfl | rfl)
    · exact ht₀
    · have hz : z = aeval t₀ P₀.leadingCoeff * z * t ^ g / (aeval t₀ P₀.leadingCoeff * t ^ g) := by
        field_simp
      have hq := div_mem hy (mul_mem hα' (pow_mem htm g))
      rwa [← hz] at hq
  · rw [h_degree_eq_4, hP₀.natDegree_eq, hadj]

theorem log_height_nat_bound_polynomial_substitution_height {L : Type} [Field L] [NumberField L] (n : ℕ) :
    Height.logHeight₁ (n : L) ≤ finrank ℚ L * n := by
  have h : (n : L) = ∑ _i ∈ Finset.range n, (1 : L) := by simp
  rw [h]
  refine (Height.logHeight₁_sum_le _ _).trans ?_
  simp only [Height.logHeight₁_one, Finset.sum_const_zero, add_zero, Finset.card_range]
  rw [totalWeight_eq_finrank]
  gcongr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Real.log_le_sub_one_of_pos (by exact_mod_cast hn)).trans (by linarith)

theorem ht_le_log_bound {L : Type} [Field L] [NumberField L] (n : ℕ) : ht (n : L) ≤ n := by
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  rw [ht, div_le_iff₀ hd]
  linarith [log_height_nat_bound_polynomial_substitution_height (L := L) n]

theorem substitution_transform_degree_bound {N : ℕ} (e : F) {r : F[X]} (hr : r.natDegree ≤ N) :
    (substitution_transform N e r).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hr
  have h1 : (C e * X + 1 : F[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  refine (natDegree_mul_le).trans ?_
  refine (add_le_add ((natDegree_mul_le).trans (add_le_add (natDegree_C _).le
    (natDegree_pow_le.trans (Nat.mul_le_mul_left k h1)))) (natDegree_X_pow_le _)).trans ?_
  omega

theorem lift_coeff_degree_squared_bound {P₀ : F[X][X]} {g : ℕ} (total_coeff_degree : bounded_bivariate_polynomial P₀ g)
    (e : F) (i : ℕ) :
    ((monic_lift_polynomial_substitution_height P₀ g e).coeff i).natDegree ≤ g * g := by
  simp only [monic_lift_polynomial_substitution_height, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h1 h2
  · omega
  · simp
  · rw [zero_add]
    refine (substitution_transform_degree_bound e (lift_coeff_degree_bound P₀ total_coeff_degree ‹_›)).trans ?_
    exact Nat.mul_le_mul_left g ((Nat.sub_le _ _).trans total_coeff_degree.1)
  · simp

end Model

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]

def poly_coeff_bound_closure_properties (r : F[X]) (β : ℝ) : Prop := ∀ j, ht (r.coeff j) ≤ β

theorem ht_zero_valuation_height_bounds_5 : ht (0 : F) = 0 := by simp [ht]

theorem ht_mul_le_valuation_height_bounds_5 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  simp only [ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

theorem height_sum_bound_height_and_iterate_bounds {ι : Type} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log s.card) (finrank ℚ F : ℝ)]

theorem small_product_of_small {r s : F[X]} {D x a b : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 3 ≤ x)
    (hD : 2 * D + 1 ≤ x) (hr : poly_coeff_bound_closure_properties r (x ^ a * (1 + H))) (hs : poly_coeff_bound_closure_properties s (x ^ b * (1 + H)))
    (hrd : r.natDegree ≤ D) (theorem_aux : s.natDegree ≤ D) :
    poly_coeff_bound_closure_properties (r * s) (x ^ (a + b + 2) * (1 + H)) := by
  intro j
  have hpos : (0 : ℝ) ≤ x ^ (a + b + 2) * (1 + H) := by positivity
  by_cases hj : j ≤ 2 * D
  · rw [coeff_mul]
    refine (height_sum_bound_height_and_iterate_bounds _ _).trans ?_
    refine (add_le_add le_rfl (Finset.sum_le_sum fun p _ =>
      (ht_mul_le_valuation_height_bounds_5 _ _).trans (add_le_add (hr _) (hs _)))).trans ?_
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    have nonvanishing_log_representation : Real.log ((j + 1 : ℕ) : ℝ) ≤ (j + 1) * (1 + H) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))
      push_cast at this ⊢
      nlinarith
    have logHeight_nat_bound : (j + 1) * (x ^ a + x ^ b + 1) ≤ x ^ (a + b + 2) := by
      have h1 : x ^ a ≤ x ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : x ^ b ≤ x ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 1 ≤ x ^ (a + b) := Nat.one_le_pow _ _ (by omega)
      have h4 : x ^ (a + b + 2) = x * (x * x ^ (a + b)) := by ring
      have h5 : j + 1 ≤ x := by omega
      rw [h4]
      calc (j + 1) * (x ^ a + x ^ b + 1) ≤ x * (3 * x ^ (a + b)) :=
            Nat.mul_le_mul h5 (by omega)
        _ ≤ x * (x * x ^ (a + b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)
    have h_card_bound_30 : ((j + 1 : ℕ) : ℝ) * ((x : ℝ) ^ a + (x : ℝ) ^ b + 1) ≤ (x : ℝ) ^ (a + b + 2) := by
      exact_mod_cast logHeight_nat_bound
    have identity_in_h : 0 ≤ 1 + H := by linarith
    push_cast at h_card_bound_30 nonvanishing_log_representation ⊢
    have hm := mul_le_mul_of_nonneg_right h_card_bound_30 identity_in_h
    linarith [nonvanishing_log_representation, hm]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by omega)), ht_zero_valuation_height_bounds_5]
    exact hpos

theorem small_monotone_exponent {r : F[X]} {x a b : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 1 ≤ x) (hab : a ≤ b)
    (hr : poly_coeff_bound_closure_properties r (x ^ a * (1 + H))) : poly_coeff_bound_closure_properties r (x ^ b * (1 + H)) := fun j =>
  (hr j).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hx) hab)
    (by linarith))

theorem small_pow_of_small {r : F[X]} {d D x a : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 3 ≤ x)
    (hD : 2 * D + 1 ≤ x) (hr : poly_coeff_bound_closure_properties r (x ^ a * (1 + H))) (hrd : r.natDegree ≤ d) :
    ∀ m, m * d ≤ D → d ≤ D → poly_coeff_bound_closure_properties (r ^ m) (x ^ (m * (a + 2)) * (1 + H))
  | 0, _, _ => fun j => by
    rw [pow_zero, coeff_one]
    split_ifs
    · simp [ht]
      linarith
    · rw [ht_zero_valuation_height_bounds_5]; positivity
  | m + 1, hm, hd => by
    rw [pow_succ, show (m + 1) * (a + 2) = m * (a + 2) + a + 2 by ring]
    exact small_product_of_small hH hx hD (small_pow_of_small hH hx hD hr hrd m (by nlinarith) hd) hr
      (natDegree_pow_le.trans (by nlinarith)) (hrd.trans hd)

theorem small_const_mul {r : F[X]} {c : F} {x a b : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 2 ≤ x)
    (hc : ht c ≤ x ^ a * (1 + H)) (hr : poly_coeff_bound_closure_properties r (x ^ b * (1 + H))) :
    poly_coeff_bound_closure_properties (C c * r) (x ^ (a + b + 1) * (1 + H)) := by
  intro j
  rw [coeff_C_mul]
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have h1 : (x : ℝ) ^ a ≤ x ^ (a + b) := pow_le_pow_right₀ hx1 (by omega)
  have h2 : (x : ℝ) ^ b ≤ x ^ (a + b) := pow_le_pow_right₀ hx1 (by omega)
  have h3 : (x : ℝ) ^ (a + b + 1) = x ^ (a + b) * x := pow_succ _ _
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have h0 : (0 : ℝ) ≤ x ^ (a + b) := by positivity
  have identity_in_h : 0 ≤ 1 + H := by linarith
  refine (ht_mul_le_valuation_height_bounds_5 _ _).trans ((add_le_add hc (hr j)).trans ?_)
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_right h1 identity_in_h, mul_le_mul_of_nonneg_right h2 identity_in_h,
    mul_le_mul_of_nonneg_left hx' (mul_nonneg h0 identity_in_h)]

theorem small_mul_X_pow {r : F[X]} {β : ℝ} (hβ : 0 ≤ β) (hr : poly_coeff_bound_closure_properties r β) (n : ℕ) :
    poly_coeff_bound_closure_properties (r * X ^ n) β := by
  intro j
  rw [coeff_mul_X_pow']
  split_ifs
  · exact hr _
  · rw [ht_zero_valuation_height_bounds_5]; exact hβ

theorem small_sum_of_small {m x a : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 2 ≤ x) (hm : m ≤ x)
    (f : ℕ → F[X]) (hf : ∀ k ∈ Finset.range m, poly_coeff_bound_closure_properties (f k) (x ^ a * (1 + H))) :
    poly_coeff_bound_closure_properties (∑ k ∈ Finset.range m, f k) (x ^ (a + 2) * (1 + H)) := by
  intro j
  rw [finsetSum_coeff]
  refine (height_sum_bound_height_and_iterate_bounds _ _).trans ?_
  refine (add_le_add le_rfl (Finset.sum_le_sum fun k hk => hf k hk j)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have identity_in_h : 0 ≤ 1 + H := by linarith
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hm' : (m : ℝ) ≤ x := by exact_mod_cast hm
  have nonvanishing_log_representation : Real.log m ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast h : (0 : ℝ) < m)]
  have h1 : (1 : ℝ) ≤ x ^ a := one_le_pow₀ (by linarith)
  have h3 : (x : ℝ) ^ (a + 2) = x ^ a * x * x := by ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [h3]
  have hA : (1 : ℝ) ≤ x ^ a * (1 + H) := by nlinarith
  have f1 : (m : ℝ) * (x ^ a * (1 + H)) ≤ x * (x ^ a * (1 + H)) :=
    mul_le_mul_of_nonneg_right hm' (by linarith)
  have f2 : (m : ℝ) ≤ x * (x ^ a * (1 + H)) := by nlinarith
  have parametric_hypotheses_imply_cardinality_bound : 2 * (x * (x ^ a * (1 + H))) ≤ x * (x * (x ^ a * (1 + H))) :=
    mul_le_mul_of_nonneg_right hx' (by positivity)
  have e1 : (x : ℝ) ^ a * x * x * (1 + H) = x * (x * (x ^ a * (1 + H))) := by ring
  rw [e1]
  linarith

theorem small_linear_binomial {e x : ℕ} {H : ℝ} (hH : 0 ≤ H) (he : e ≤ x) :
    poly_coeff_bound_closure_properties (C (e : F) * X + 1) (x ^ 1 * (1 + H)) := by
  have hx : ((e : ℕ) : ℝ) ≤ x ^ 1 * (1 + H) := by
    have : ((e : ℕ) : ℝ) ≤ x := by exact_mod_cast he
    nlinarith
  have h0 : (0 : ℝ) ≤ x ^ 1 * (1 + H) := by positivity
  intro j
  rw [coeff_add, coeff_C_mul_X, coeff_one]
  split_ifs
  · omega
  · simpa using (ht_le_log_bound e).trans hx
  · simpa [ht] using h0
  · simpa [ht] using h0

theorem small_transformed_polynomial {r : F[X]} {N e x a : ℕ} {H : ℝ} (hH : 0 ≤ H) (hx : 3 ≤ x)
    (hD : 2 * N + 1 ≤ x) (he : e ≤ x) (hN : 1 ≤ N) (hr : poly_coeff_bound_closure_properties r (x ^ a * (1 + H)))
    (hrd : r.natDegree ≤ N) : poly_coeff_bound_closure_properties (substitution_transform N (e : F) r) (x ^ (a + 3 * N + 3) * (1 + H)) := by
  unfold substitution_transform
  refine small_sum_of_small (a := a + 3 * N + 1) hH (by omega) (by omega) _ fun k hk => ?_
  have hk' : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hrd
  have h_linear_map_3 := small_linear_binomial (F := F) hH he (H := H)
  have house_pow_le_pow_house := small_pow_of_small hH hx hD h_linear_map_3 ((natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))) k (by omega) hN
  have c_power_form := small_monotone_exponent hH (by omega) (show k * (1 + 2) ≤ 3 * N by omega) house_pow_le_pow_house
  have hC := small_const_mul hH (by omega) (hr k) c_power_form
  rw [show a + 3 * N + 1 = a + 3 * N + 1 from rfl]
  exact small_mul_X_pow (by positivity) hC _

theorem coeff_height_le_bound (P₀ : F[X][X]) (i j : ℕ) :
    ht ((P₀.coeff i).coeff j) ≤ max_coeff_nat_abs P₀ := by
  by_cases hi : i ∈ P₀.support
  · by_cases hj : j ∈ (P₀.coeff i).support
    · refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j ∈ (P₀.coeff i).support,
        ht ((P₀.coeff i).coeff j)) (fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _) hi)
      exact Finset.single_le_sum (f := fun j => ht ((P₀.coeff i).coeff j))
        (fun _ _ => height_nonneg_height_reduction_main_theorem _) hj
    · rw [notMem_support_iff.mp hj, ht_zero_valuation_height_bounds_5]
      exact poly_height_nonneg_iterate_growth_and_height_nonneg P₀
  · rw [notMem_support_iff.mp hi, coeff_zero, ht_zero_valuation_height_bounds_5]
    exact poly_height_nonneg_iterate_growth_and_height_nonneg P₀

end measure_minkowski_constructions

end growth_function_hypothesis

end valuation_height_bounds_4.heights_valuations_kahler
