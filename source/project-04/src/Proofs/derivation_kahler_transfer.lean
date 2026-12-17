import Proofs.dual_derivations_valuation_2
import Proofs.formal_smoothness_derivations
import Proofs.valuation_subring_log_map
import Proofs.kaehler_differential_span_2
import Proofs.valuation_submodule
import Proofs.valuation_subring_preserve

namespace bounded_height_framework.schneider_transcendence_height.formal_smoothness_dual_derivations

open Matrix

noncomputable def main_iteration_to {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) : Derivation k K K :=
  Derivation.mk' ((φ.restrictScalars k) ∘ₗ (δ : L →ₗ[k] L) ∘ₗ (IsScalarTower.toAlgHom k K L).toLinearMap)
    fun x y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        IsScalarTower.coe_toAlgHom', map_mul, Derivation.leibniz, LinearMap.coe_restrictScalars,
        Derivation.coeFn_coe, smul_eq_mul]
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem derivation_transfer_eval {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (φ : L →ₗ[K] K) (δ : Derivation k L L) (x : K) :
    main_iteration_to φ δ x = φ (δ (algebraMap K L x)) := rfl

theorem kaehler_differential_dual_basis_expansion {k F : Type} [Field k] [Field F] [Algebra k F] {p : ℕ} (σ : Fin p → F)
    (D₀ : Fin p → Derivation k F F) (h_eventually_2 : ∀ a b, D₀ a (σ b) = if a = b then 1 else 0) {y : F}
    (hy : KaehlerDifferential.D k F y ∈ Submodule.span F (Set.range fun a => KaehlerDifferential.D k F (σ a))) :
    KaehlerDifferential.D k F y = ∑ a, D₀ a y • KaehlerDifferential.D k F (σ a) := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
  have hwa : ∀ b, D₀ b y = w b := by
    intro b
    have := congrArg (D₀ b).liftKaehlerDifferential hw
    simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, h_eventually_2, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    exact this.symm
  rw [← hw]
  exact Finset.sum_congr rfl fun a _ => by rw [hwa]

private theorem compDer_apply {k L : Type} [Field k] [Field L] [Algebra k L]
    (f : Ω[L⁄k] →ₗ[L] L) (δ : Derivation k L Ω[L⁄k]) (x : L) : f.compDer δ x = f (δ x) := rfl

theorem valuation_wronskian_maximization (hR : alg_closed_projection_existence) {k K L : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L] [IsAlgClosed L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (O : ValuationSubring K) (E : IntermediateField k K) {p : ℕ} (τ : Fin p → E) (T : Finset K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hτ : IsTranscendenceBasis k τ) :
    ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
      (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ det_ratio_def D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
        O.valuation (det_ratio_def D z) ≤ O.valuation (det_ratio_def D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
          (∀ i, O.valuation (z i) = 1) → O.valuation (det_ratio_def D z) < O.valuation (det_ratio_def D u)) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  set ι := algebraMap K L with hι
  obtain ⟨obtain_extension, h_extension_5⟩ := extension_with_local_integrability (L := L) O
  have algebra_map_mem_3 : ∀ a : k, algebraMap k L a ∈ obtain_extension := fun a => by
    rw [IsScalarTower.algebraMap_apply k K L]; exact (h_extension_5 _).mpr (hk a)
  have hQ : ∀ q : ℚ, (q : L) ∈ obtain_extension := fun q => by simpa using algebra_map_mem_3 (q : k)
  have h_rat_in_o : ∀ q : ℚ, (q : K) ∈ O := fun q => by simpa using hk (q : k)
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (y : F), y ≠ 0 → (A.valuation y < 1 ↔ y⁻¹ ∉ A) := by
    intro F _ A y hy
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)),
      not_le]
  have h_map_ne_zero : ∀ x : K, x ≠ 0 → ι x ≠ 0 := fun x hx => (map_ne_zero ι).mpr hx
  have valuation_lt_one_iff_2 : ∀ x : K, obtain_extension.valuation (ι x) < 1 ↔ O.valuation x < 1 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [key obtain_extension _ (h_map_ne_zero x hx), key O _ hx, ← map_inv₀, h_extension_5]
  have hv1 : ∀ x : K, obtain_extension.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    intro x
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, obtain_extension.valuation_le_one_iff, O.valuation_le_one_iff, h_extension_5, valuation_lt_one_iff_2]
  have log_height_rational_bound : ∀ q : ℚ, q ≠ 0 → obtain_extension.valuation (q : L) = 1 := by
    intro q hq
    refine le_antisymm ((obtain_extension.valuation_le_one_iff _).mpr (hQ q)) (not_lt.mp fun h => ?_)
    rw [key obtain_extension _ (by exact_mod_cast hq)] at h
    exact h (by simpa using hQ q⁻¹)
  obtain ⟨l, hl, u0, h_valuation_prop, val_prop_witness, h_last_bound_2⟩ : ∃ l : L → ℚ, valuation_function_property obtain_extension l ∧ ∃ u0 : K, u0 ∈ E ∧ u0 ≠ 0 ∧
      ((∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1) → l (ι u0) ≠ 0) := by
    by_cases h : ∃ y ∈ E, y ≠ 0 ∧ O.valuation y ≠ 1
    · obtain ⟨y, h_y_witness_2, hy0, hy1⟩ := h
      obtain ⟨l, hl, hensel_lift_result⟩ := exists_nonvanishing_valuation_log obtain_extension (h_map_ne_zero y hy0) (by rwa [Ne, hv1])
      exact ⟨l, hl, y, h_y_witness_2, hy0, fun _ => hensel_lift_result⟩
    · exact ⟨fun _ => 0, ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩, 1, E.one_mem, one_ne_zero,
        fun h' => absurd h' h⟩
  set tau_map : Fin p → L := fun a => ι (τ a : K) with term_gytbti
  have h_alg_indep_4 : AlgebraicIndependent k tau_map :=
    hτ.1.map' (f := (IsScalarTower.toAlgHom k K L).comp E.val) ((algebraMap K L).injective.comp Subtype.val_injective)
  obtain ⟨bounded_valuation_property_valuation_bounds_4, hDL⟩ := derivation_basis_with_identity_matrix tau_map h_alg_indep_4
  set formal_etale_algebraic_uniqueness : IntermediateField k L := E.map (IsScalarTower.toAlgHom k K L) with h_etale_field
  have h_uniq_iff : ∀ y, y ∈ formal_etale_algebraic_uniqueness ↔ ∃ x ∈ E, ι x = y := fun y => by simp [h_etale_field, hι]
  set g : L → Fin p → L := fun y a => bounded_valuation_property_valuation_bounds_4 a y / y with hg
  have exp_nilpotent_intertiner : ∀ y ∈ formal_etale_algebraic_uniqueness, log_derivatives k y = ∑ a, g y a • KaehlerDifferential.D k L (tau_map a) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (h_uniq_iff y).mp hy
    rw [log_derivatives, kaehler_differential_dual_basis_expansion tau_map bounded_valuation_property_valuation_bounds_4 hDL (kaehler_differential_span_of_transcendence_basis E τ hτ hx), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [smul_smul, hg, hι, div_eq_inv_mul]
  obtain ⟨r, hr1, norm_inv_two_real_le_one⟩ := hR k L obtain_extension l formal_etale_algebraic_uniqueness (T.image ι) algebra_map_mem_3 hl
  have hr0 : ∀ c, r (0, c) = (0, c) := fun c => by simpa using hr1 1 formal_etale_algebraic_uniqueness.one_mem c
  set matrix_entry_size_bound := T.filter (· ≠ 0) with w_matrix_bound
  obtain ⟨covering_property_fast_growing_bounds_algebraic, log_height_nonneg_5, h_covering⟩ := exists_finite_subset_for_finite_family obtain_extension l formal_etale_algebraic_uniqueness
    (matrix_entry_size_bound.image fun z => r (log_derivatives k (ι z), (l (ι z) : L))) (by
      simp only [Finset.mem_image, w_matrix_bound, Finset.mem_filter]
      rintro _ ⟨z, ⟨hypothesis_z, norm_nonneg_z⟩, rfl⟩
      exact norm_inv_two_real_le_one _ (Finset.mem_image_of_mem _ hypothesis_z) (h_map_ne_zero z norm_nonneg_z))
  set Y : Finset L := covering_property_fast_growing_bounds_algebraic ∪ Finset.univ.image tau_map ∪ {ι u0} with hY
  have hYE : ∀ y ∈ Y, y ∈ formal_etale_algebraic_uniqueness ∧ y ≠ 0 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at hy
    rcases hy with (hy | ⟨a, rfl⟩) | rfl
    · exact log_height_nonneg_5 hy
    · exact ⟨(h_uniq_iff _).mpr ⟨_, (τ a).2, rfl⟩, h_alg_indep_4.ne_zero a⟩
    · exact ⟨(h_uniq_iff _).mpr ⟨_, h_valuation_prop, rfl⟩, h_map_ne_zero _ val_prop_witness⟩
  have matrix_det_ne_zero : (Matrix.of fun a i => g (tau_map i) a).det ≠ 0 := by
    have : (Matrix.of fun a i => g (tau_map i) a) = Matrix.diagonal fun i => (tau_map i)⁻¹ := by
      ext a i
      simp only [hg, of_apply, hDL, diagonal_apply]
      split_ifs with h
      · subst h; simp [div_eq_inv_mul]
      · simp
    rw [this, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (h_alg_indep_4.ne_zero i)
  obtain ⟨h_basis_ext_3, h_basis_ext_2, h_extension_2, h_basis_ext⟩ := basis_extension_with_valuation_control obtain_extension Y g
    ⟨tau_map, fun i => by simp [hY], matrix_det_ne_zero⟩
  choose! e he independent_on_Z using h_basis_ext
  set G : Matrix (Fin p) (Fin p) L := Matrix.of fun a i => g (h_basis_ext_3 i) a with hG
  have h_iso : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr h_extension_2)
  set κ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i => ∑ a, G⁻¹ i a • (bounded_valuation_property_valuation_bounds_4 a).liftKaehlerDifferential with hκ
  have h_kappa_eq_sum : ∀ i y, κ i (log_derivatives k y) = ∑ a, G⁻¹ i a * g y a := by
    intro i y
    simp only [hκ, LinearMap.sum_apply, LinearMap.smul_apply, log_derivatives, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, hg, div_eq_inv_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h_kappa_identity : ∀ i j, κ i (log_derivatives k (h_basis_ext_3 j)) = if i = j then 1 else 0 := by
    intro i j
    rw [h_kappa_eq_sum]
    have := congrFun (congrFun h_iso i) j
    simpa [Matrix.mul_apply, hG, Matrix.one_apply] using this
  have kappa_log_deriv : ∀ y ∈ Y, ∀ i, κ i (log_derivatives k y) = e y i := by
    intro y hy i
    rw [h_kappa_eq_sum, independent_on_Z y hy]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ a, G⁻¹ i a * (e y j * g (h_basis_ext_3 j) a) = e y j * (G⁻¹ * G) i j := by
      intro j
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [hG, of_apply]; ring
    simp only [h1, h_iso, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hrel : ∀ y ∈ Y, log_derivatives k y = ∑ i, e y i • log_derivatives k (h_basis_ext_3 i) := by
    intro y hy
    have hu : ∀ i, log_derivatives k (h_basis_ext_3 i) = ∑ a, g (h_basis_ext_3 i) a • KaehlerDifferential.D k L (tau_map a) :=
      fun i => exp_nilpotent_intertiner _ (hYE _ (h_basis_ext_2 i)).1
    rw [exp_nilpotent_intertiner y (hYE y hy).1]
    simp_rw [hu, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have := congrFun (independent_on_Z y hy) a
    simpa [Finset.sum_apply, mul_comm] using this
  have hV : ∀ y ∈ Y, obtain_extension.valuation (∑ i, e y i * (l (h_basis_ext_3 i) : L) - l y) < 1 := by
    intro y hy
    have := valuation_linear_combination_bound_formal_smoothness_dual_derivations hR obtain_extension l algebra_map_mem_3 hl (ι := Option (Fin p)) (fun o => o.elim y h_basis_ext_3)
      (fun o => by cases o <;> simp [(hYE _ hy).2, (hYE _ (h_basis_ext_2 _)).2])
      (fun o => o.elim (-1) (e y)) (fun o => by cases o <;> simp [he y hy, obtain_extension.neg_mem _ obtain_extension.one_mem])
      (by simp [Fintype.sum_option, hrel y hy])
    simpa [Fintype.sum_option, sub_eq_neg_add] using this
  have iota_u0_in_y : ι u0 ∈ Y := by simp [hY]
  set s : L := (((l (ι u0))⁻¹ : ℚ) : L) with hs
  set ℓ : Fin p → (Ω[L⁄k] →ₗ[L] L) := fun i =>
    κ i ∘ₗ (LinearMap.fst L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) -
      (s * κ i (log_derivatives k (ι u0))) • (LinearMap.snd L _ L ∘ₗ r ∘ₗ LinearMap.inl L _ L) with hℓ
  have kaehler_diff_eq_kappa : ∀ y ∈ formal_etale_algebraic_uniqueness, ∀ i, ℓ i (KaehlerDifferential.D k L y) = κ i (KaehlerDifferential.D k L y) := by
    intro y hy i
    simp [hℓ, hr1 y hy 0]
  have kaehler_diff_delta : ∀ i j, ℓ i (KaehlerDifferential.D k L (h_basis_ext_3 j)) = if i = j then h_basis_ext_3 j else 0 := by
    intro i j
    rw [kaehler_diff_eq_kappa _ (hYE _ (h_basis_ext_2 j)).1]
    have hD : KaehlerDifferential.D k L (h_basis_ext_3 j) = h_basis_ext_3 j • log_derivatives k (h_basis_ext_3 j) := by
      rw [log_derivatives, smul_smul, mul_inv_cancel₀ (hYE _ (h_basis_ext_2 j)).2, one_smul]
    rw [hD, map_smul, h_kappa_identity, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hN : ∀ w ∈ extended_span k obtain_extension l (↑covering_property_fast_growing_bounds_algebraic : Set L), (∀ i, κ i w.1 ∈ obtain_extension) ∧ w.2 ∈ obtain_extension ∧
      obtain_extension.valuation (∑ i, κ i w.1 * (l (h_basis_ext_3 i) : L) - w.2) < 1 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨y, ⟨term_drmezt, hy0⟩, rfl⟩ | ⟨c, hc, rfl⟩
      · have h_y_in_y : y ∈ Y := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.mp term_drmezt))
        refine ⟨fun i => ?_, hQ _, ?_⟩
        · rw [kappa_log_deriv y h_y_in_y i]; exact he y h_y_in_y i
        · simp only [kappa_log_deriv y h_y_in_y]; exact hV y h_y_in_y
      · refine ⟨fun i => by simp, (obtain_extension.valuation_le_one_iff _).mp (le_of_lt hc), by simpa using hc⟩
    | zero => simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      refine ⟨fun i => by simpa using add_mem (h₁.1 i) (h₂.1 i), add_mem h₁.2.1 h₂.2.1, ?_⟩
      have : ∑ i, κ i (w₁ + w₂).1 * (l (h_basis_ext_3 i) : L) - (w₁ + w₂).2 =
          (∑ i, κ i w₁.1 * l (h_basis_ext_3 i) - w₁.2) + (∑ i, κ i w₂.1 * l (h_basis_ext_3 i) - w₂.2) := by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Finset.sum_add_distrib]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h₁.2.2 h₂.2.2)
    | smul a w _ h =>
      have h1 : (a • w).1 = (a : L) • w.1 := by rw [Prod.smul_fst, ← algebraMap_smul L a w.1]; rfl
      have h2 : (a • w).2 = (a : L) * w.2 := by rw [Prod.smul_snd]; rfl
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [h1, map_smul, smul_eq_mul]; exact mul_mem a.2 (h.1 i)
      · rw [h2]; exact mul_mem a.2 h.2.1
      · have : ∑ i, κ i (a • w).1 * (l (h_basis_ext_3 i) : L) - (a • w).2 =
            (a : L) * (∑ i, κ i w.1 * l (h_basis_ext_3 i) - w.2) := by
          simp only [h1, h2, map_smul, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]
        rw [this, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((obtain_extension.valuation_le_one_iff _).mpr a.2)) h.2.2
  have log_deriv_identity : ∀ z i, ℓ i (log_derivatives k (ι z)) = κ i (r (log_derivatives k (ι z), (l (ι z) : L))).1 -
      s * κ i (log_derivatives k (ι u0)) * ((r (log_derivatives k (ι z), (l (ι z) : L))).2 - l (ι z)) := by
    intro z i
    have h_log_deriv_eq_2 : r (log_derivatives k (ι z), 0) = r (log_derivatives k (ι z), (l (ι z) : L)) - (0, (l (ι z) : L)) := by
      rw [← hr0, ← map_sub]; simp
    simp [hℓ, h_log_deriv_eq_2]
  have h_kappa_in_set : ∀ z ∈ matrix_entry_size_bound, (∀ i, κ i (r (log_derivatives k (ι z), (l (ι z) : L))).1 ∈ obtain_extension) ∧
      (r (log_derivatives k (ι z), (l (ι z) : L))).2 ∈ obtain_extension ∧
      obtain_extension.valuation (∑ i, κ i (r (log_derivatives k (ι z), (l (ι z) : L))).1 * (l (h_basis_ext_3 i) : L) -
        (r (log_derivatives k (ι z), (l (ι z) : L))).2) < 1 :=
    fun z hz => hN _ (h_covering _ (Finset.mem_image_of_mem _ hz))
  have h_log_deriv : ∀ z ∈ matrix_entry_size_bound, ∀ i, ℓ i (log_derivatives k (ι z)) ∈ obtain_extension := by
    intro z hz i
    obtain ⟨h1, h2, -⟩ := h_kappa_in_set z hz
    rw [log_deriv_identity]
    refine sub_mem (h1 i) (mul_mem (mul_mem (hQ _) ?_) (sub_mem h2 (hQ _)))
    rw [kappa_log_deriv _ iota_u0_in_y]; exact he _ iota_u0_in_y i
  have h_nonzero_implies_bound : l (ι u0) ≠ 0 → ∀ z ∈ matrix_entry_size_bound,
      obtain_extension.valuation (∑ i, ℓ i (log_derivatives k (ι z)) * (l (h_basis_ext_3 i) : L) - l (ι z)) < 1 := by
    intro h_z_2 z hz
    obtain ⟨h1, h2, h3⟩ := h_kappa_in_set z hz
    set x := r (log_derivatives k (ι z), (l (ι z) : L)) with hx
    have group_action_jet_smoothness : s * (l (ι u0) : L) = 1 := by
      rw [hs, Rat.cast_inv]; exact inv_mul_cancel₀ (by exact_mod_cast h_z_2)
    have fiber_product_construction : ∑ i, ℓ i (log_derivatives k (ι z)) * (l (h_basis_ext_3 i) : L) - l (ι z) =
        (∑ i, κ i x.1 * l (h_basis_ext_3 i) - x.2) - s * (x.2 - l (ι z)) * (∑ i, e (ι u0) i * l (h_basis_ext_3 i) - l (ι u0)) := by
      simp only [log_deriv_identity, kappa_log_deriv _ iota_u0_in_y, sub_mul, Finset.sum_sub_distrib]
      rw [show ∑ i, s * e (ι u0) i * (x.2 - l (ι z)) * (l (h_basis_ext_3 i) : L) =
          s * (x.2 - l (ι z)) * ∑ i, e (ι u0) i * l (h_basis_ext_3 i) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      linear_combination ((l (ι z) : L) - x.2) * group_action_jet_smoothness
    rw [fiber_product_construction]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 ?_)
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) (hV _ iota_u0_in_y)
    exact (obtain_extension.valuation_le_one_iff _).mpr (mul_mem (hQ _) (sub_mem h2 (hQ _)))
  set S : Finset L := matrix_entry_size_bound.biUnion fun z => insert (∑ i, ℓ i (log_derivatives k (ι z)) * (l (h_basis_ext_3 i) : L))
    (Finset.univ.image fun i => ℓ i (log_derivatives k (ι z))) with hS
  obtain ⟨φ, hφ1, quasiconvex_descendant⟩ := flat_quasiconvex_descendant O obtain_extension h_extension_5 S
  have h_phi_inv : ∀ x : K, φ (ι x) = x := fun x => by
    rw [hι, Algebra.algebraMap_eq_smul_one, map_smul, hφ1, smul_eq_mul, mul_one]
  set joint_transcendence_witness : Fin p → Derivation k K K := fun i => main_iteration_to φ ((ℓ i).compDer (KaehlerDifferential.D k L)) with h_diff_det
  set D₀ : Fin p → Derivation k K K := fun a => main_iteration_to φ (bounded_valuation_property_valuation_bounds_4 a) with h_eventually_2
  have hu : ∀ j, ∃ x ∈ E, ι x = h_basis_ext_3 j := fun j => (h_uniq_iff _).mp (hYE _ (h_basis_ext_2 j)).1
  choose u u_exists_x h_witness_54 using hu
  have hu0 : ∀ j, u j ≠ 0 := fun j h => (hYE _ (h_basis_ext_2 j)).2 (by rw [← h_witness_54, h, map_zero])
  have h_joint_trans_witness : ∀ i j, joint_transcendence_witness i (u j) = if i = j then u j else 0 := by
    intro i j
    simp only [h_diff_det, derivation_transfer_eval, compDer_apply, ← hι, h_witness_54, kaehler_diff_delta]
    split_ifs
    · rw [← h_witness_54, h_phi_inv]
    · simp
  have h_delta_property : ∀ a b, D₀ a (τ b : K) = if a = b then 1 else 0 := by
    intro a b
    simp only [h_eventually_2, derivation_transfer_eval, ← hι]
    have := hDL a b
    simp only [term_gytbti] at this
    rw [this]
    split_ifs
    · exact hφ1
    · simp
  have hE : ∀ (Δ : Derivation k K K) j, Δ (u j) = ∑ a, Δ (τ a : K) * D₀ a (u j) := by
    intro Δ j
    have homogeneous_submodule_as_span := kaehler_differential_span_of_transcendence_basis (L := K) E τ hτ (u_exists_x j)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at homogeneous_submodule_as_span
    have h2 := congrArg Δ.liftKaehlerDifferential (kaehler_differential_dual_basis_expansion (fun a => (τ a : K)) D₀ h_delta_property homogeneous_submodule_as_span)
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, mul_comm] using h2
  obtain ⟨D, h_dual_deriv_2, h_dual_deriv_3, hDz⟩ := existence_of_dual_derivations_formal_smoothness_dual_derivations (fun a => (τ a : K)) D₀ u hu0 hE joint_transcendence_witness h_joint_trans_witness
  have witness_eq_phi : ∀ z ∈ matrix_entry_size_bound, ∀ i, joint_transcendence_witness i z / z = φ (ℓ i (log_derivatives k (ι z))) := by
    intro z hz i
    have norm_nonneg_z : z ≠ 0 := (Finset.mem_filter.mp hz).2
    simp only [h_diff_det, derivation_transfer_eval, compDer_apply, ← hι]
    have hD : KaehlerDifferential.D k L (ι z) = ι z • log_derivatives k (ι z) := by
      rw [log_derivatives, smul_smul, mul_inv_cancel₀ (h_map_ne_zero z norm_nonneg_z), one_smul]
    rw [hD, map_smul, smul_eq_mul, hι, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ norm_nonneg_z]
  refine ⟨u, D, u_exists_x, h_dual_deriv_2, h_dual_deriv_3, fun z hz => ?_⟩
  set A : Matrix (Fin p) (Fin p) K := Matrix.of fun a i => joint_transcendence_witness a (z i) / z i with hA
  have h_det_eq : det_ratio_def joint_transcendence_witness z = A.det := rfl
  have a_in_o : ∀ a i, A a i ∈ O := by
    intro a i
    by_cases h0 : z i = 0
    · simp [hA, h0]
    · have hypothesis_z : z i ∈ matrix_entry_size_bound := Finset.mem_filter.mpr ⟨hz i, h0⟩
      simp only [hA, of_apply, witness_eq_phi _ hypothesis_z]
      refine (quasiconvex_descendant _ ?_).1 (h_log_deriv _ hypothesis_z a)
      simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨z i, hypothesis_z, Or.inr ⟨a, rfl⟩⟩
  have hpos : 0 < O.valuation (det_ratio_def D u) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_dual_deriv_3)
  rw [hDz z, map_mul]
  refine ⟨mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (h_det_eq ▸ det_mem_valuation_subring_intermediate_field_integral_subalgebra O A a_in_o)), fun hui hzu => ?_⟩
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hui
  have h_z_2 : l (ι u0) ≠ 0 := h_last_bound_2 ⟨u i0, u_exists_x i0, hu0 i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩
  have hq : (fun i => l (h_basis_ext_3 i)) ≠ 0 := by
    intro h0
    have := hV _ iota_u0_in_y
    simp only [show ∀ i, l (h_basis_ext_3 i) = 0 from fun i => congrFun h0 i, Rat.cast_zero, mul_zero,
      Finset.sum_const_zero, zero_sub, Valuation.map_neg] at this
    rw [log_height_rational_bound _ h_z_2] at this
    exact lt_irrefl _ this
  refine mul_lt_of_lt_one_right hpos ?_
  rw [h_det_eq]
  refine determinant_valuation_bound_rational O h_rat_in_o A a_in_o (fun i => l (h_basis_ext_3 i)) hq fun j => ?_
  have norm_nonneg_z : z j ≠ 0 := fun h => by
    have := hzu j
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hypothesis_z : z j ∈ matrix_entry_size_bound := Finset.mem_filter.mpr ⟨hz j, norm_nonneg_z⟩
  have hsum : ∑ i, (l (h_basis_ext_3 i) : K) * A i j = φ (∑ i, ℓ i (log_derivatives k (ι (z j))) * (l (h_basis_ext_3 i) : L)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA, of_apply, witness_eq_phi _ hypothesis_z]
    rw [mul_comm _ ((l (h_basis_ext_3 i) : ℚ) : L), show ((l (h_basis_ext_3 i) : ℚ) : L) = ι ((l (h_basis_ext_3 i) : ℚ) : K) by simp [hι], hι,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hsum]
  refine (quasiconvex_descendant _ ?_).2 ?_
  · simp only [hS, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨z j, hypothesis_z, Or.inl rfl⟩
  · have := h_nonzero_implies_bound h_z_2 (z j) hypothesis_z
    have h_l_zero : l (ι (z j)) = 0 := hl.2 _ ((hv1 _).mpr (hzu j))
    simpa [h_l_zero] using this

end bounded_height_framework.schneider_transcendence_height.formal_smoothness_dual_derivations
