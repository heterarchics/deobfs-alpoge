module
public import Proofs.derivation_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.main_implication_framework.aeval_ring_hom_localization
open derivation_logarithmic_matrix Matrix Filter

theorem matrix_product_det_expansion_valuation_size_multiplicative {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [CommRing R] (X : Matrix n m R) (C : Matrix m n R) :
    (X * C).det = ∑ B : n → m, (∏ a, X a (B a)) * (C.submatrix B id).det := by
  simp only [det_apply', mul_apply, submatrix_apply, id, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl m)) _ _ fun p => ?_
  have h := (Equiv.prod_comp σ (fun a => X a (p (σ.symm a)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

theorem size_mul {K : Type} [Field K] (σ : ultrametric_data K) {f g : K} (hf : f ∈ σ.z.A) (hg : g ∈ σ.z.A) :
    σ.size (f * g) = σ.size f * σ.size g := by
  simp only [ultrametric_data.size, valuation_data_diophantine_approximation_framework_2.val, dif_pos hf, dif_pos hg, dif_pos (σ.z.A.mul_mem hf hg)]
  rw [← map_mul σ.w, ← map_mul σ.z.φ]
  rfl

theorem valuation_size_nonneg {K : Type} [Field K] (σ : ultrametric_data K) (g : K) : 0 ≤ σ.size g :=
  σ.w.nonneg _

theorem size_inv {K : Type} [Field K] (σ : ultrametric_data K) {g : K} (hg : g ∈ σ.z.A) (hg' : g⁻¹ ∈ σ.z.A)
    (h0 : g ≠ 0) : σ.size g * σ.size g⁻¹ = 1 := by
  rw [← size_mul σ hg hg', mul_inv_cancel₀ h0]
  simp only [ultrametric_data.size, valuation_data_diophantine_approximation_framework_2.val, dif_pos σ.z.A.one_mem]
  rw [show (⟨1, σ.z.A.one_mem⟩ : σ.z.A) = 1 from rfl, map_one, map_one]

theorem valuation_size_lower_bound {K : Type} [Field K] (σ : ultrametric_data K) {g : K} (hg : g ∈ σ.z.A) (hg' : g⁻¹ ∈ σ.z.A)
    (h0 : g ≠ 0) {n₀ n : ℕ} (hle : σ.size g⁻¹ ≤ σ.μ ^ n₀) (hn : n₀ ≤ n) : 1 ≤ σ.μ ^ n * σ.size g := by
  have hs := valuation_size_nonneg σ g
  calc (1 : ℝ) = σ.size g * σ.size g⁻¹ := (size_inv σ hg hg' h0).symm
    _ ≤ σ.size g * σ.μ ^ n₀ := mul_le_mul_of_nonneg_left hle hs
    _ ≤ σ.size g * σ.μ ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ σ.one_le hn) hs
    _ = σ.μ ^ n * σ.size g := mul_comm _ _

section Valuation
variable {M Γ : Type*} [Field M] [LinearOrderedCommGroupWithZero Γ]

theorem valuation_inverse_le_one (v : Valuation M Γ) {x : M} (h : 1 ≤ v x) : v x⁻¹ ≤ 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_le.2 zero_lt_one h
  have hm : v x * v x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  by_contra hc
  have : (1 : Γ) < v x * v x⁻¹ :=
    calc (1 : Γ) < v x⁻¹ := not_le.1 hc
      _ = 1 * v x⁻¹ := (one_mul _).symm
      _ ≤ v x * v x⁻¹ := by gcongr
  exact this.ne' hm

theorem valuation_inverse_lt_one_valuation_size_multiplicative (v : Valuation M Γ) {x : M} (h : 1 < v x) : v x⁻¹ < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt.2 zero_le' h
  have hm : v x * v x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  by_contra hc
  have : (1 : Γ) < v x * v x⁻¹ :=
    calc (1 : Γ) < v x := h
      _ = v x * 1 := (mul_one _).symm
      _ ≤ v x * v x⁻¹ := by gcongr; exact not_lt.1 hc
  exact this.ne' hm

theorem valuation_sum_one_coefficient_bound (v : Valuation M Γ) {ι : Type*} (s : Finset ι) (p c : ι → M)
    (hp : ∀ i, v (p i) ≤ 1) (h : ∑ i ∈ s, p i * c i = 1) : ∃ i, 1 ≤ v (c i) := by
  by_contra hc
  have hlt : v (∑ i ∈ s, p i * c i) < 1 := v.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hp i)).trans_lt (not_le.1 fun h' => hc ⟨i, h'⟩)
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem valuation_sum_one_strict_coefficient_bound (v : Valuation M Γ) {ι : Type*} (s : Finset ι) (p c : ι → M)
    (hp : ∀ i, v (p i) < 1) (h : ∑ i ∈ s, p i * c i = 1) : ∃ i, 1 < v (c i) := by
  by_contra hc
  have hlt : v (∑ i ∈ s, p i * c i) < 1 := v.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (not_lt.1 fun h' => hc ⟨i, h'⟩)).trans_lt (hp i)
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

end Valuation

end bounded_height_framework.V.main_implication_framework.aeval_ring_hom_localization

namespace bounded_height_framework.V.main_implication_framework
open derivation_logarithmic_matrix Matrix Filter bounded_height_framework.V.main_implication_framework.aeval_ring_hom_localization

theorem trivial_proposition_holds_derivation_valuation_extension : main_implication_chain_4_derivation_valuation_extension := by
  intro dual ext lift limit uniform_valuation_bound_valuation_bound_construction top K _ _ κ s t ξ E T hξ hE hT
  classical
  by_contra kernel_nonzero
  have hce : ∀ q : Finset (Fin t → K) × Finset K × Finset K × ℕ, ∃ σ : ultrametric_data K,
      σ.tendsto_cubic_bound q.2.2.1 (q.2.1.filter (· ∈ (⊥ : IntermediateField ℚ K))) ∧ ∀ τ ∈ q.1,
      (∀ a, τ a ∈ adjoin_with_base κ T) → ∀ B : Fin t → Fin s,
      ¬ (1 ≤ σ.μ ^ q.2.2.2 * σ.size (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B) τ) ∧ (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) →
        1 < σ.size (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)) := by
    intro q
    by_contra h
    refine kernel_nonzero ⟨q.1.filter (fun τ => ∀ a, τ a ∈ adjoin_with_base κ T), q.2.1.filter (· ∈ (⊥ : IntermediateField ℚ K)),
      q.2.2.1, q.2.2.2, fun τ hτ => (Finset.mem_filter.1 hτ).2, fun c hc => (Finset.mem_filter.1 hc).2,
      fun σ hσ => ?_⟩
    by_contra h'
    exact h ⟨σ, hσ, fun τ hτ reindexed_eq_t B hB => h' ⟨τ, Finset.mem_filter.2 ⟨hτ, reindexed_eq_t⟩, B, hB⟩⟩
  choose σ h_good_regime ht_result using hce
  let U : Ultrafilter (Finset (Fin t → K) × Finset K × Finset K × ℕ) := Ultrafilter.of atTop
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (h_homogeneous_2 : Finset (Fin t → K)) (S₀ G₀ : Finset K) (n₀ : ℕ),
      ∀ᶠ q in U.toFilter, h_homogeneous_2 ⊆ q.1 ∧ S₀ ⊆ q.2.1 ∧ G₀ ⊆ q.2.2.1 ∧ n₀ ≤ q.2.2.2 := by
    intro h_homogeneous_2 S₀ G₀ n₀
    refine (show ∀ᶠ q in U.toFilter, (h_homogeneous_2, S₀, G₀, n₀) ≤ q from
      Ultrafilter.of_le atTop (eventually_ge_atTop (h_homogeneous_2, S₀, G₀, n₀))).mono fun q hq => ?_
    rw [Prod.le_def, Prod.le_def, Prod.le_def] at hq
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  have hA : ∀ g : K, ∀ᶠ q in U.toFilter, g ∈ (σ q).z.A := fun g =>
    (homogeneous_form_eval_diophantine_approximation_main_2 ∅ ∅ {g} 0).mono fun q hq => (h_good_regime q).1 g (hq.2.2.1 (Finset.mem_singleton_self g))
  obtain ⟨O, hO⟩ := limit K _ U σ hA
  let M := AlgebraicClosure K
  have hQ : ∀ r : ℚ, (r : M) ∈ O := by
    intro r
    rw [← map_ratCast (algebraMap K M) r, (hO (r : K)).1]
    refine ⟨1, (homogeneous_form_eval_diophantine_approximation_main_2 ∅ {(r : K)} ∅ 0).mono fun q hq => ?_⟩
    rw [pow_one]
    exact (h_good_regime q).2 _ (Finset.mem_filter.2 ⟨hq.2.1 (Finset.mem_singleton_self _),
      IntermediateField.mem_bot.2 ⟨r, eq_ratCast _ r⟩⟩)
  obtain ⟨bs, hsub, hbs⟩ := exists_isTranscendenceBasis_superset (hT.to_subtype_range)
  obtain ⟨D₀, h_eventually_2⟩ := dual K κ bs ((↑) : bs → K) hbs
  let separating_polynomial : Fin t → Derivation ℚ K K := fun a => D₀ ⟨T a, hsub ⟨a, rfl⟩⟩
  have h_sep_poly_zero : ∀ a, ∀ y ∈ κ, separating_polynomial a y = 0 := fun a => h_eventually_2.1 _
  have h_separating_poly : ∀ a b, separating_polynomial a (T b) = if a = b then 1 else 0 := by
    intro a b
    refine (h_eventually_2.2 ⟨T a, hsub ⟨a, rfl⟩⟩ ⟨T b, hsub ⟨b, rfl⟩⟩).trans ?_
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (hT.injective (congrArg Subtype.val h'))
  choose hensel_lift_main height_theta_bound using fun a => lift K (separating_polynomial a)
  have h_sum_le_height : ∀ a (g : K), hensel_lift_main a (algebraMap K M g) = algebraMap K M (separating_polynomial a g) := height_theta_bound
  have valuation_subring_integral_2 : ∀ b, T b ≠ 0 := hT.ne_zero
  let K₀ : IntermediateField ℚ M := (adjoin_with_base κ T).map (IsScalarTower.toAlgHom ℚ K M)
  have hK₀ : ∀ y ∈ adjoin_with_base κ T, algebraMap K M y ∈ K₀ := fun y hy => (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have t_in_adjoin : ∀ b, T b ∈ adjoin_with_base κ T := fun b =>
    (le_sup_right : IntermediateField.adjoin ℚ (Set.range T) ≤ adjoin_with_base κ T)
      (IntermediateField.subset_adjoin ℚ _ ⟨b, rfl⟩)
  have subset_adjoin_base : ∀ y ∈ κ, y ∈ adjoin_with_base κ T := fun y hy => (le_sup_left : κ ≤ adjoin_with_base κ T) hy
  obtain ⟨finite_subset_k0, h_all_in_k0, h_top⟩ := top M O hQ K₀ (Finset.univ.image fun j => algebraMap K M (ξ j))
    fun g _ => IntermediateField.mem_top
  have hJ₀ : wronskian_determinant_diophantine_approximation_framework_2_2 hensel_lift_main (fun a => algebraMap K M (T a)) ≠ 0 := by
    have h_matrix_def_2 : wronskian_determinant_diophantine_approximation_framework_2_2 hensel_lift_main (fun a => algebraMap K M (T a)) = ∏ i, (algebraMap K M (T i))⁻¹ := by
      rw [← Matrix.det_diagonal]
      simp only [wronskian_determinant_diophantine_approximation_framework_2_2]
      congr 1
      ext a i
      simp only [Matrix.of_apply, h_sum_le_height, h_separating_poly, Matrix.diagonal_apply]
      split_ifs with h <;> simp [h]
    rw [h_matrix_def_2]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((map_ne_zero _).2 (valuation_subring_integral_2 i))
  obtain ⟨τ, D', h_val_bound_10, h_analytic_transcendence, hD', h_log_le⟩ := uniform_valuation_bound_valuation_bound_construction M O t hensel_lift_main (finite_subset_k0 ∪ Finset.univ.image fun a => algebraMap K M (T a)) _
    (fun a => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))) hJ₀
  have h_all_in_k : ∀ a, τ a ∈ K₀ := by
    intro a
    rcases Finset.mem_union.1 (h_val_bound_10 a) with h | h
    · exact h_all_in_k0 _ h
    · obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
      rw [← hb]
      exact hK₀ _ (t_in_adjoin b)
  have hpre : ∀ a, ∃ y ∈ adjoin_with_base κ T, algebraMap K M y = τ a := fun a => by
    obtain ⟨y, hy, h⟩ := (IntermediateField.mem_map _).1 (h_all_in_k a)
    exact ⟨y, hy, h⟩
  choose h_pre h_chosen_val h_quaternion_member using hpre
  have g_nonzero_tau : ∀ i, τ i ≠ 0 := by
    intro i h
    apply h_analytic_transcendence
    simp only [wronskian_determinant_diophantine_approximation_framework_2_2]
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h]
  have h_nonzero_7 : ∀ a, h_pre a ≠ 0 := fun a h => g_nonzero_tau a (by rw [← h_quaternion_member, h, map_zero])
  have delta_identity : ∀ a i, D' a (τ i) = if a = i then τ i else 0 := by
    intro a i
    have h := hD' a (τ i)
    by_cases hai : a = i
    · subst hai
      rw [Function.update_eq_self, div_self h_analytic_transcendence] at h
      rw [if_pos rfl]
      exact (div_eq_one_iff_eq (g_nonzero_tau a)).1 h
    · have hz : wronskian_determinant_diophantine_approximation_framework_2_2 hensel_lift_main (Function.update τ a (τ i)) = 0 := by
        simp only [wronskian_determinant_diophantine_approximation_framework_2_2]
        exact Matrix.det_zero_of_column_eq hai fun k => by simp [Function.update_apply]
      rw [hz, zero_div, div_eq_zero_iff] at h
      rw [if_neg hai]
      exact h.resolve_right (g_nonzero_tau i)
  have d_prime_vanishes : ∀ a, ∀ y ∈ κ, D' a (algebraMap K M y) = 0 := by
    intro a y hy
    by_cases hy0 : y = 0
    · rw [hy0, map_zero, map_zero]
    have h := hD' a (algebraMap K M y)
    have hz : wronskian_determinant_diophantine_approximation_framework_2_2 hensel_lift_main (Function.update τ a (algebraMap K M y)) = 0 := by
      simp only [wronskian_determinant_diophantine_approximation_framework_2_2]
      exact Matrix.det_eq_zero_of_column_eq_zero a fun k => by simp [h_sum_le_height, h_sep_poly_zero k y hy]
    rw [hz, zero_div, div_eq_zero_iff] at h
    exact h.resolve_right ((map_ne_zero _).2 hy0)
  choose D'' h_d_double_prime w_degree_bound using fun a =>
    h_top (O.valuation (τ a) ≠ 1) (D' a) fun g hg => h_log_le a g (Finset.mem_union_left _ hg)
  let x : Fin t → Fin s → M := fun a j => D'' a (algebraMap K M (ξ j)) / algebraMap K M (ξ j)
  have hxB : ∀ a j, valuation_condition_on_derivation O (O.valuation (τ a) ≠ 1) (D'' a) (algebraMap K M (ξ j)) :=
    fun a j => w_degree_bound a _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have xi_ne_zero : ∀ j, ξ j ≠ 0 := hξ.1.ne_zero
  have ratio_e_over_iota : ∀ j k, E j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    have h := hE.2 j k
    split_ifs at h ⊢ with hjk
    · exact (div_eq_one_iff_eq (xi_ne_zero k)).1 h
    · exact (div_eq_zero_iff.1 h).resolve_right (xi_ne_zero k)
  have h_sum_eval : ∀ (f : Fin s → Derivation ℚ K M) (y : K), (∑ j, f j) y = ∑ j, f j y := fun f y => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have exp_nilpotent_intertiner : ∀ a (y : K), D'' a (algebraMap K M y) = ∑ j, x a j * algebraMap K M (E j y) := by
    intro a
    have happ : ∀ y, (Derivation.compAlgebraMap K (D'' a) -
        ∑ j, x a j • (Algebra.linearMap K M).compDer (E j)) y =
        D'' a (algebraMap K M y) - ∑ j, x a j * algebraMap K M (E j y) := fun y => by
      rw [Derivation.sub_apply, h_sum_eval]
      rfl
    have h0 := ext K κ M (Fin s) ξ hξ
      (Derivation.compAlgebraMap K (D'' a) - ∑ j, x a j • (Algebra.linearMap K M).compDer (E j)) ?_ ?_
    · intro y
      have := happ y
      rw [h0, Derivation.zero_apply] at this
      exact (sub_eq_zero.1 this.symm)
    · intro y hy
      rw [happ, h_d_double_prime a _ (hK₀ _ (subset_adjoin_base y hy)), d_prime_vanishes a y hy]
      simp [hE.1 _ y hy]
    · intro k
      rw [happ]
      simp only [ratio_e_over_iota, apply_ite, map_zero, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, x]
      rw [div_mul_cancel₀ _ ((map_ne_zero _).2 (xi_ne_zero k)), sub_self]
  let C : Matrix (Fin s) (Fin t) M := Matrix.of fun j i => algebraMap K M (E j (h_pre i) / h_pre i)
  have hXC : Matrix.of x * C = 1 := by
    ext a i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := exp_nilpotent_intertiner a (h_pre i)
    rw [h_quaternion_member, h_d_double_prime a _ (h_all_in_k i), delta_identity] at h1
    simp only [Matrix.of_apply, C, map_div₀, h_quaternion_member]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← h1]
    split_ifs with h
    · subst h; exact div_self (g_nonzero_tau _)
    · exact zero_div _
  have h_det_formula : ∀ B : Fin t → Fin s, (C.submatrix B id).det = algebraMap K M (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B) h_pre) := by
    intro B
    simp only [wronskian_determinant_diophantine_approximation_framework_2_2]
    rw [RingHom.map_det]
    congr 1
  have hsum : ∑ B : Fin t → Fin s, (∏ a, x a (B a)) * algebraMap K M (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B) h_pre) = 1 := by
    calc _ = ∑ B : Fin t → Fin s, (∏ a, Matrix.of x a (B a)) * (C.submatrix B id).det := by
          simp only [h_det_formula, Matrix.of_apply]
      _ = 1 := by rw [← matrix_product_det_expansion_valuation_size_multiplicative, hXC, Matrix.det_one]
  have hx1 : ∀ a j, O.valuation (x a j) ≤ 1 := fun a j => (hxB a j).1
  obtain ⟨B₁, hB₁⟩ := valuation_sum_one_coefficient_bound O.valuation Finset.univ _ _
    (fun B => by rw [map_prod]; exact Finset.prod_le_one' fun a _ => hx1 a (B a)) hsum
  have hc₁ : wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B₁) h_pre ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hB₁
    exact not_le.2 zero_lt_one hB₁
  have h_wronskian_inv_mem : algebraMap K M (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B₁) h_pre)⁻¹ ∈ O := by
    rw [map_inv₀]
    exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact valuation_inverse_le_one _ hB₁)
  obtain ⟨n₀, hn₀⟩ := ((hO _).1).1 h_wronskian_inv_mem
  have h_det_norm_lower_bound : ∀ᶠ q in U.toFilter, (σ q).μ = 1 ∧ (∀ j, (σ q).size (ξ j) = 1) ∧
      ∃ a, (σ q).size (h_pre a) ≠ 1 := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2 {h_pre} ∅ ∅ n₀, hA (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B₁) h_pre), hA (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B₁) h_pre)⁻¹, hn₀]
      with q hq h1 h2 h3
    have h := ht_result q h_pre (hq.1 (Finset.mem_singleton_self _)) h_chosen_val B₁
    have hle := valuation_size_lower_bound (σ q) h1 h2 hc₁ h3 hq.2.2.2
    by_contra hn
    exact h ⟨hle, fun hμ h_val_bound_6 => Or.inr fun a => by
      by_contra ha
      exact hn ⟨hμ, h_val_bound_6, a, ha⟩⟩
  have hμ1 : ∀ᶠ q in U.toFilter, (σ q).μ = 1 := h_det_norm_lower_bound.mono fun q h => h.1
  have valuation_eq_one_2 : ∀ j, O.valuation (algebraMap K M (ξ j)) = 1 := by
    intro j
    have hle : O.valuation (algebraMap K M (ξ j)) ≤ 1 := (O.valuation_le_one_iff _).2
      ((hO _).1.2 ⟨0, h_det_norm_lower_bound.mono fun q h => (h.2.1 j).le.trans (pow_zero _).ge⟩)
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    obtain ⟨q, h1, h2⟩ := (((hO _).2.1 hlt 0).and h_det_norm_lower_bound).exists
    rw [pow_zero, one_mul, h2.2.1 j] at h1
    exact lt_irrefl _ h1
  obtain ⟨a₀, ha₀⟩ : ∃ a, ∀ᶠ q in U.toFilter, (σ q).size (h_pre a) ≠ 1 := by
    by_contra hno
    have cubic_diophantine_bound_for_helper_fn : ∀ᶠ q in U.toFilter, ∀ a, (σ q).size (h_pre a) = 1 := by
      rw [Filter.eventually_all]
      intro a
      exact (Ultrafilter.eventually_not.2 fun h => hno ⟨a, h⟩).mono fun q hq => not_not.1 hq
    obtain ⟨q, h1, h2⟩ := (h_det_norm_lower_bound.and cubic_diophantine_bound_for_helper_fn).exists
    obtain ⟨a, ha⟩ := h1.2.2
    exact ha (h2 a)
  have h_tau_ne_one : O.valuation (τ a₀) ≠ 1 := by
    intro h1
    rw [← h_quaternion_member] at h1
    have hm : algebraMap K M (h_pre a₀) ∈ O := (O.valuation_le_one_iff _).1 h1.le
    have hm' : algebraMap K M (h_pre a₀)⁻¹ ∈ O := by
      rw [map_inv₀]
      exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
    obtain ⟨n₁, hn₁⟩ := (hO _).1.1 hm
    obtain ⟨n₂, hn₂⟩ := (hO _).1.1 hm'
    obtain ⟨q, hμ, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ :=
      (hμ1.and (hn₁.and (hn₂.and ((hA (h_pre a₀)).and ((hA (h_pre a₀)⁻¹).and ha₀))))).exists
    rw [hμ, one_pow] at h2 h3
    have hp := size_inv (σ q) h4 h5 (h_nonzero_7 a₀)
    have hs := valuation_size_nonneg (σ q) (h_pre a₀)
    have hs' := valuation_size_nonneg (σ q) (h_pre a₀)⁻¹
    exact reduction_coordinate_height_dichotomy (le_antisymm h2 (by nlinarith))
  have height_bound_bilinear : ∀ j, O.valuation (x a₀ j) < 1 := fun j => (hxB a₀ j).2 h_tau_ne_one (valuation_eq_one_2 j)
  obtain ⟨B₂, hB₂⟩ := valuation_sum_one_strict_coefficient_bound O.valuation Finset.univ _ _
    (fun B => by
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
      exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun a _ => hx1 a (B a))).trans_lt (height_bound_bilinear _)) hsum
  have hc₂ : wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B₂) h_pre ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hB₂
    exact not_lt.2 zero_le' hB₂
  have wronskian_valuation_lt_one : O.valuation (algebraMap K M (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B₂) h_pre)⁻¹) < 1 := by
    rw [map_inv₀]
    exact valuation_inverse_lt_one_valuation_size_multiplicative _ hB₂
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := (((hO _).2.1 wronskian_valuation_lt_one 0).and (hμ1.and ((hA (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B₂) h_pre)).and
    ((hA (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B₂) h_pre)⁻¹).and (homogeneous_form_eval_diophantine_approximation_main_2 {h_pre} ∅ ∅ 0))))).exists
  rw [pow_zero, one_mul] at h1
  have hp := size_inv (σ q) h3 h4 hc₂
  have hs := valuation_size_nonneg (σ q) (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B₂) h_pre)
  have hs' := valuation_size_nonneg (σ q) (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B₂) h_pre)⁻¹
  have hgt : 1 < (σ q).size (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B₂) h_pre) := by nlinarith
  exact ht_result q h_pre (h5.1 (Finset.mem_singleton_self _)) h_chosen_val B₂
    ⟨by rw [h2, one_pow, one_mul]; exact hgt.le, fun _ _ => Or.inl hgt⟩

end bounded_height_framework.V.main_implication_framework
