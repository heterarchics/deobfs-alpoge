import Proofs.submodule_rank_pair_property
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.pair_submodule_rank_partition

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

def vanishing_submodule_pair_submodule_rank_partition (hL : conjecture_bundle_reduced_basis_valuation) (G : Finset (valuation_subring_data_reduced_basis_valuation k F)) : Submodule k F where
  carrier := {f | ∀ P ∈ G, P.upper_tail_sup 0 f}
  add_mem' {a b} ha hb P hP := hL.multiplicative_to_additive_valuation k F P 0 a b (ha P hP) (hb P hP)
  zero_mem' _ _ := Or.inl rfl
  smul_mem' c f hf P hP := by
    rw [Algebra.smul_def]
    simpa using P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (P.zero_algebraMap hL.trivial_on_base c) (hf P hP)

theorem vanishing_submodule_pow_closed (hL : conjecture_bundle_reduced_basis_valuation) {G : Finset (valuation_subring_data_reduced_basis_valuation k F)} {U : Submodule k F}
    (h : U ≤ vanishing_submodule_pair_submodule_rank_partition hL G) : ∀ n : ℕ, U ^ n ≤ vanishing_submodule_pair_submodule_rank_partition hL G
  | 0 => by
    rw [pow_zero, Submodule.one_le]
    intro P _
    simpa using P.zero_algebraMap hL.trivial_on_base (1 : k)
  | n + 1 => by
    rw [pow_succ, Submodule.mul_le]
    intro a ha b hb P hP
    simpa using P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (vanishing_submodule_pow_closed hL h n ha P hP) (h hb P hP)

def valuation_map_to_function (hL : conjecture_bundle_reduced_basis_valuation) {G : Finset (valuation_subring_data_reduced_basis_valuation k F)} (M : Submodule k F) (hM : M ≤ vanishing_submodule_pair_submodule_rank_partition hL G) :
    M →ₗ[k] (↥G → k) where
  toFun f P := P.1.val f.1
  map_add' f g := by
    funext P
    exact P.1.val_add_height_bound_valuation_framework hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx (hM f.2 P.1 P.2) (hM g.2 P.1 P.2)
  map_smul' c f := by
    funext P
    change P.1.val (c • f.1) = c * P.1.val f.1
    rw [Algebra.smul_def, P.1.valuation_val_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx
      (P.1.zero_algebraMap hL.trivial_on_base c) (hM f.2 P.1 P.2),
      P.1.val_algebraMap_eq_id hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx]

theorem val_preserves_finite_product (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.upper_tail_sup 0 (f i)) :
    P.val (∏ i ∈ s, f i) = ∏ i ∈ s, P.val (f i) ∧ P.upper_tail_sup 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using P.val_algebraMap_eq_id hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx (1 : k)
    · simpa using P.zero_algebraMap hL.trivial_on_base (1 : k)
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.valuation_val_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx h3 h2, h1]
    exact ⟨rfl, by simpa using P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio h3 h2⟩

theorem frame_valuation_vanishing (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) {P : valuation_subring_data_reduced_basis_valuation k F} (hP : X.K P = 0) {f : F}
    (hf : f ∈ X.R 2 0) : P.upper_tail_sup 0 f := by
  have h := (hL.valuation_ring_membership k F ((2 : ℤ) • X.K + 0) f).mp hf P
  simpa [hP] using h

def finsupp_indicator_of_finset (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) : divisor_data k F := ∑ P ∈ S, Finsupp.single P 1

omit [alg_closed_char_zero_with_transcendental_ext k F] in
open Classical in
theorem finsupp_indicator_eval (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) (P : valuation_subring_data_reduced_basis_valuation k F) :
    finsupp_indicator_of_finset S P = if P ∈ S then 1 else 0 := by
  unfold finsupp_indicator_of_finset
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem finsupp_indicator_support_card (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) : (finsupp_indicator_of_finset S).degree_2 = S.card := by
  classical
  unfold finsupp_indicator_of_finset
  induction S using Finset.induction_on with
  | empty => simp [divisor_data.degree_2]
  | insert a s ha ih =>
    have h1 : divisor_data.degree_2 (Finsupp.single a (1 : ℤ) : divisor_data k F) = 1 := by
      unfold divisor_data.degree_2
      exact Finsupp.sum_single_index rfl
    rw [Finset.sum_insert ha, divisor_data.add_is_additive, ih, h1, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem membership_in_scaled_kernel_minus_span (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) {S : Finset (valuation_subring_data_reduced_basis_valuation k F)}
    (hK : ∀ P ∈ S, X.K P = 0) (f : F) :
    f ∈ bounded_element_submodule k ((2 : ℤ) • X.K - finsupp_indicator_of_finset S) ↔ f ∈ X.R 2 0 ∧ ∀ P ∈ S, P.val f = 0 := by
  have hR : f ∈ X.R 2 0 ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-((2 : ℤ) * X.K P)) f := by
    rw [show X.R 2 0 = bounded_element_submodule k ((2 : ℤ) • X.K + 0) from rfl, hL.valuation_ring_membership k F]
    simp
  rw [hR, hL.valuation_ring_membership k F]
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    finsupp_indicator_eval]
  constructor
  · intro h
    refine ⟨fun P => P.val_mono_valuation_algebraic_properties_3 ?_ (h P), fun P hP => ?_⟩
    · split_ifs <;> omega
    · have h1 := h P
      simp only [hP, ↓reduceIte, hK P hP] at h1
      apply P.val_one_eq hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx
      rw [map_zero, sub_zero]
      exact P.val_mono_valuation_algebraic_properties_3 (by norm_num) h1
  · rintro ⟨h, h0⟩ P
    by_cases hP : P ∈ S
    · have h2 := h P
      rw [hK P hP] at h2
      have h1 := P.val_residue_exists hL.val_residue_approx (P.val_mono_valuation_algebraic_properties_3 (by norm_num) h2)
      rw [h0 P hP, map_zero, sub_zero] at h1
      simp only [hP, ↓reduceIte, hK P hP]
      exact P.val_mono_valuation_algebraic_properties_3 (by norm_num) h1
    · simpa [hP] using h P

theorem rank_of_scaled_kernel_minus_span (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) (S : Finset (valuation_subring_data_reduced_basis_valuation k F))
    (hS : S.card + 2 < 2 * genus_2 k F) :
    (finrank k (bounded_element_submodule k ((2 : ℤ) • X.K - finsupp_indicator_of_finset S)) : ℤ) = 3 * genus_2 k F - 3 - S.card := by
  have total_coeff_degree : ((2 : ℤ) • X.K - finsupp_indicator_of_finset S).degree_2 = 2 * (2 * genus_2 k F - 2) - S.card := by
    rw [divisor_data.degree_sub, divisor_data.divisor_smul_coeff, hL.rank_formula_3 k F X, finsupp_indicator_support_card]
  rw [hL.finrank_degree k F _ (by rw [total_coeff_degree]; omega), total_coeff_degree]
  ring

open Classical in
theorem existence_of_functional_submodule (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (hU : U ≤ X.R 2 0) (hc : 3 * genus_2 k F ≤ finrank k U + c + 3)
    (B G : Finset (valuation_subring_data_reduced_basis_valuation k F)) (h_bound_ge : Disjoint B G) (hK : ∀ P ∈ B ∪ G, X.K P = 0)
    (hsize : B.card + G.card + 2 < 2 * genus_2 k F) :
    ∃ Y : Submodule k (↥G → k), G.card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ u ∈ U, (∀ P ∈ B, P.val u = 0) ∧ ∀ P : ↥G, y P = P.1.val u := by
  have h_param_ineq : ∀ P ∈ B, X.K P = 0 := fun P hP => hK P (Finset.mem_union_left G hP)
  have hKG : ∀ P ∈ G, X.K P = 0 := fun P hP => hK P (Finset.mem_union_right B hP)
  have hR : X.R 2 0 = bounded_element_submodule k ((2 : ℤ) • X.K - finsupp_indicator_of_finset ∅) := by
    simp [Frame.R, finsupp_indicator_of_finset]
  have : FiniteDimensional k (X.R 2 0) := hL.h_finite_dim_7 k F _
  have : FiniteDimensional k (bounded_element_submodule k ((2 : ℤ) • X.K - finsupp_indicator_of_finset B)) := hL.h_finite_dim_7 k F _
  have : FiniteDimensional k (bounded_element_submodule k ((2 : ℤ) • X.K - finsupp_indicator_of_finset (B ∪ G))) := hL.h_finite_dim_7 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have h_comm_bound : bounded_element_submodule k ((2 : ℤ) • X.K - finsupp_indicator_of_finset B) ≤ X.R 2 0 :=
    fun f hf => ((membership_in_scaled_kernel_minus_span hL X h_param_ineq f).mp hf).1
  have inf_le_vanishing : U ⊓ bounded_element_submodule k ((2 : ℤ) • X.K - finsupp_indicator_of_finset B) ≤ vanishing_submodule_pair_submodule_rank_partition hL G :=
    fun f hf P hP => frame_valuation_vanishing hL X (hKG P hP) (hU (Submodule.mem_inf.mp hf).1)
  let φ := valuation_map_to_function hL _ inf_le_vanishing
  refine ⟨LinearMap.range φ, ?_, ?_⟩
  · have existence_of_differentiable_determinant_function : ∀ v : LinearMap.ker φ, (v.1.1 : F) ∈ bounded_element_submodule k ((2 : ℤ) • X.K - finsupp_indicator_of_finset (B ∪ G)) := by
      intro v
      have hv1 := (membership_in_scaled_kernel_minus_span hL X h_param_ineq v.1.1).mp (Submodule.mem_inf.mp v.1.2).2
      refine (membership_in_scaled_kernel_minus_span hL X hK v.1.1).mpr ⟨hv1.1, fun P hP => ?_⟩
      rcases Finset.mem_union.mp hP with theta_in_nonunits | hPG
      · exact hv1.2 P theta_in_nonunits
      · exact congrFun (LinearMap.mem_ker.mp v.2) ⟨P, hPG⟩
    let ψ : LinearMap.ker φ →ₗ[k] bounded_element_submodule k ((2 : ℤ) • X.K - finsupp_indicator_of_finset (B ∪ G)) :=
      LinearMap.codRestrict _ (Submodule.subtype _ ∘ₗ (LinearMap.ker φ).subtype) existence_of_differentiable_determinant_function
    have hψ : Function.Injective ψ := by
      intro a b hab
      have := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext this)
    have e1 := LinearMap.finrank_range_add_finrank_ker φ
    have e2 := LinearMap.finrank_le_finrank_of_injective hψ
    have eval_one_neg_three_sum_twelve := Submodule.finrank_sup_add_finrank_inf_eq U (bounded_element_submodule k ((2 : ℤ) • X.K - finsupp_indicator_of_finset B))
    have eval_one_plus_three_sum_twelve : finrank k ↥(U ⊔ bounded_element_submodule k ((2 : ℤ) • X.K - finsupp_indicator_of_finset B)) ≤ finrank k (X.R 2 0) :=
      Submodule.finrank_mono (sup_le hU h_comm_bound)
    have pair_zero_eq_encode_decode_state := rank_of_scaled_kernel_minus_span hL X ∅ (by simp; omega)
    have f1 := rank_of_scaled_kernel_minus_span hL X B (by omega)
    have f2 := rank_of_scaled_kernel_minus_span hL X (B ∪ G) (by rw [Finset.card_union_of_disjoint h_bound_ge]; omega)
    rw [← hR] at pair_zero_eq_encode_decode_state
    rw [Finset.card_union_of_disjoint h_bound_ge] at f2
    simp only [Finset.card_empty, CharP.cast_eq_zero, sub_zero] at pair_zero_eq_encode_decode_state
    omega
  · intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    exact ⟨v.1, (Submodule.mem_inf.mp v.2).1,
      ((membership_in_scaled_kernel_minus_span hL X h_param_ineq v.1).mp (Submodule.mem_inf.mp v.2).2).2, fun P => rfl⟩

open Classical in
theorem filter_coe_finset_card {α : Type} (s : Finset α) (p : α → Prop) :
    (Finset.univ.filter fun x : ↥s => p x.1).card = (s.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext a
  simp [and_comm]

end bounded_height_framework.reduced_basis_valuation.Pair.pair_submodule_rank_partition
