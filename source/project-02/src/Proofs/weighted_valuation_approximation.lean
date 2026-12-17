import Proofs.valuation_finitary_sum_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial
open scoped NNReal Classical

section section_name_62

variable {L K : Type} [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K]

def valuation_weighted_by_neg_min (n : ℕ) (y : K) : divisor_data L K :=
  divisor_data.witt_vector_curry fun P : valuation_subring_data_reduced_basis_valuation L K => -((n : ℤ) * min 0 (P.to_fin_conversion y))

theorem valuation_weighted_unfold (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : y ≠ 0) (n : ℕ) (P : valuation_subring_data_reduced_basis_valuation L K) :
    valuation_weighted_by_neg_min n y P = -((n : ℤ) * min 0 (P.to_fin_conversion y)) := by
  unfold valuation_weighted_by_neg_min
  refine divisor_data.finite_support_sum_eval _ ((hC.valuation_finite_support_3 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem membership_in_weighted_valuation_ball (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ bounded_element_submodule L (valuation_weighted_by_neg_min n y) ↔ ∀ P : valuation_subring_data_reduced_basis_valuation L K, P.upper_tail_sup ((n : ℤ) * min 0 (P.to_fin_conversion y)) q := by
  rw [hC.valuation_ring_membership L K]
  simp only [valuation_weighted_unfold hC hy, neg_neg]

theorem support_subset_of_finite_set (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : y ≠ 0) :
    (property_closed_under_division L y).support ⊆ (hC.valuation_finite_support_3 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, valuation_agrees_with hC.valuation_finite_support_3 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem degree_of_weighted_valuation (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (valuation_weighted_by_neg_min n y : divisor_data L K).degree_2 = n * (property_closed_under_division L y).derivation_negativity_degree := by
  have hE : (valuation_weighted_by_neg_min n y : divisor_data L K).support ⊆ (hC.valuation_finite_support_3 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, valuation_weighted_unfold hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold divisor_data.degree_2 divisor_data.derivation_negativity_degree
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (support_subset_of_finite_set hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [valuation_weighted_unfold hC hy, valuation_agrees_with hC.valuation_finite_support_3 hy]
  rcases le_total (P.to_fin_conversion y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem existence_of_negative_valuation_place (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : valuation_subring_data_reduced_basis_valuation L K, Q.to_fin_conversion y < 0 ∧ 1 ≤ (property_closed_under_division L y).derivation_negativity_degree := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := torsion_point_exponential hC hy
  have hQ' : Q.to_fin_conversion y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold divisor_data.derivation_negativity_degree
  rw [Finsupp.sum_of_support_subset _ (support_subset_of_finite_set hC hy0) _ (fun _ _ => by simp)]
  have h_weighted_eq : Q ∈ (hC.valuation_finite_support_3 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(property_closed_under_division L y Q)) := by
        rw [valuation_agrees_with hC.valuation_finite_support_3 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(property_closed_under_division L y P))) (fun P _ => le_max_left _ _) h_weighted_eq

theorem approximation_with_valuation_convergence (hC : conjecture_bundle_reduced_basis_valuation) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (valuation_subring_data_reduced_basis_valuation L K)) (hT : ∀ P ∈ T, P.upper_tail_sup 0 y) (h : valuation_subring_data_reduced_basis_valuation L K → K) (hh : ∀ P : valuation_subring_data_reduced_basis_valuation L K, P.upper_tail_sup 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.upper_tail_sup 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : valuation_subring_data_reduced_basis_valuation L K, P.upper_tail_sup ((n : ℤ) * min 0 (P.to_fin_conversion y)) f := by
  obtain ⟨Q, hQ, -⟩ := existence_of_negative_valuation_place hC hy
  have pair_second_component : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.approx_one_extra_reg L K T Q h (fun _ => 1) pair_second_component
  refine ⟨f, (-(Q.to_fin_conversion f)).toNat, hf1, fun n hn P => ?_⟩
  have exists_orthogonal_nilpotent_element : (n : ℤ) * min 0 (P.to_fin_conversion y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.to_fin_conversion y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.to_fin_conversion y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.to_fin_conversion f)).toNat ≤ n := hn
      omega
  · by_cases wronskian_vanishing_membership : P ∈ T
    · have h1 : P.upper_tail_sup 1 (f - h P) := hf1 P wronskian_vanishing_membership
      have h2 : P.upper_tail_sup 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.multiplicative_to_additive_valuation L K P 0 _ _ (P.val_mono_valuation_algebraic_properties_3 (by norm_num) h1) (hh P)
      exact P.val_mono_valuation_algebraic_properties_3 exists_orthogonal_nilpotent_element h2
    · exact P.val_mono_valuation_algebraic_properties_3 exists_orthogonal_nilpotent_element (hf2 P wronskian_vanishing_membership hPQ)

theorem valuation_additivity_valuation_residue_field_approximation (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation L K) {a a' : K} (ha : P.upper_tail_sup 0 a) (ha' : P.upper_tail_sup 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx ha ha'

theorem valuation_scalar_multiplicativity (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation L K) {a : K} (ha : P.upper_tail_sup 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (P.zero_algebraMap hC.trivial_on_base c) ha,
    P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]

end section_name_62

theorem approximation_submodule_existence_conditional_valuation_residue_field_approximation_3 : approximation_submodule_existence_conditional_valuation_residue_field_approximation_2 := by
  intro hC L _ S y B π hy hB
  have hy0 : ∀ i, y i ≠ 0 := fun i => by simpa using hy i 0
  have hreg : ∀ γ ∈ B ∪ B.image π, γ.2.upper_tail_sup 0 (y γ.1) := by
    intro γ hγ
    rcases Finset.mem_union.1 hγ with h | h
    · exact (hB γ h).1
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h
      exact (hB β hβ).2.1
  have h_special_point : ∀ (β : S.dependent_pair_type) (i : S.ι), ∃ f : S.K i, ∃ m : ℕ,
      (∀ P ∈ (B ∪ B.image π).preimage (Sigma.mk i) sigma_mk_injective.injOn,
        P.upper_tail_sup 1 (f - algebraMap L (S.K i) (if (⟨i, P⟩ : S.dependent_pair_type) = β then 1 else 0))) ∧
      ∀ n ≥ m, ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), P.upper_tail_sup ((n : ℤ) * min 0 (P.to_fin_conversion (y i))) f := by
    intro β i
    exact approximation_with_valuation_convergence hC (hy i) _ (fun P hP => hreg ⟨i, P⟩ (Finset.mem_preimage.1 hP)) _
      (fun P => P.zero_algebraMap hC.trivial_on_base _)
  choose f m hf1 hf2 using h_special_point
  refine ⟨∑ β ∈ B, ∑ i, m β i + ∑ i, 2 * genus_2 L (S.K i), fun n hn => ?_⟩
  have hmn : ∀ β ∈ B, ∀ i, m β i ≤ n := fun β hβ i =>
    le_trans (le_trans (Finset.single_le_sum (f := fun j => m β j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun β => ∑ j, m β j) (fun _ _ => Nat.zero_le _) hβ))
      (le_trans (Nat.le_add_right _ _) hn)
  haveI hfin : ∀ i, FiniteDimensional L (bounded_element_submodule L (valuation_weighted_by_neg_min n (y i))) := fun i => hC.h_finite_dim_7 L (S.K i) _
  set W : Submodule L (∀ i, S.K i) := Submodule.pi Set.univ fun i => bounded_element_submodule L (valuation_weighted_by_neg_min n (y i)) with hW
  have h_int_structure : ∀ q, q ∈ W ↔ ∀ β : S.dependent_pair_type, β.2.upper_tail_sup ((n : ℤ) * min 0 (β.2.to_fin_conversion (y β.1))) (q β.1) := by
    intro q
    rw [hW, Submodule.mem_pi]
    constructor
    · intro h β
      exact (membership_in_weighted_valuation_ball hC (hy0 β.1) n (q β.1)).1 (h β.1 (Set.mem_univ _)) β.2
    · intro h i _
      exact (membership_in_weighted_valuation_ball hC (hy0 i) n (q i)).2 fun P => h ⟨i, P⟩
  have h_upper_tail_bound : ∀ q ∈ W, ∀ γ ∈ B ∪ B.image π, γ.2.upper_tail_sup 0 (q γ.1) := by
    intro q hq γ hγ
    have h1 := (h_int_structure q).1 hq γ
    rcases hreg γ hγ with h0 | h0
    · exact absurd h0 (hy0 _)
    · rwa [min_eq_left h0, mul_zero] at h1
  have hB1 : ∀ β ∈ B, β ∈ B ∪ B.image π := fun β h => Finset.mem_union_left _ h
  have etale_lifting_3 : ∀ β ∈ B, π β ∈ B ∪ B.image π := fun β h =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem π h)
  let e : W ≃ₗ[L] (∀ i, bounded_element_submodule L (valuation_weighted_by_neg_min n (y i))) :=
    { toFun := fun w i => ⟨w.1 i, (Submodule.mem_pi.1 w.2) i (Set.mem_univ _)⟩
      invFun := fun u => ⟨fun i => (u i).1, Submodule.mem_pi.2 fun i _ => (u i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : FiniteDimensional L W := LinearEquiv.finiteDimensional e.symm
  let φ : W →ₗ[L] (B → L) :=
    { toFun := fun w β => β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1)
      map_add' := by
        intro w w'
        funext β
        simp only [Submodule.coe_add, Pi.add_apply]
        rw [valuation_additivity_valuation_residue_field_approximation hC _ (h_upper_tail_bound _ w.2 _ (hB1 _ β.2)) (h_upper_tail_bound _ w'.2 _ (hB1 _ β.2)),
          valuation_additivity_valuation_residue_field_approximation hC _ (h_upper_tail_bound _ w.2 _ (etale_lifting_3 _ β.2)) (h_upper_tail_bound _ w'.2 _ (etale_lifting_3 _ β.2))]
        ring
      map_smul' := by
        intro c w
        funext β
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [valuation_scalar_multiplicativity hC _ (h_upper_tail_bound _ w.2 _ (hB1 _ β.2)),
          valuation_scalar_multiplicativity hC _ (h_upper_tail_bound _ w.2 _ (etale_lifting_3 _ β.2))]
        ring }
  have hφ : ∀ w β, φ w β = β.1.2.val (w.1 β.1.1) - (π β.1).2.val (w.1 (π β.1).1) := fun _ _ => rfl
  have hwB : ∀ β : B, (fun i => f β.1 i) ∈ W := fun β =>
    (h_int_structure _).2 fun γ => hf2 β.1 γ.1 n (hmn β.1 β.2 γ.1) γ.2
  have complex_sign_to_zmod2 : ∀ (β : S.dependent_pair_type) (γ : S.dependent_pair_type), γ ∈ B ∪ B.image π →
      γ.2.val (f β γ.1) = if γ = β then 1 else 0 := by
    intro β γ hγ
    refine γ.2.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx ?_
    exact hf1 β γ.1 γ.2 (Finset.mem_preimage.2 hγ)
  have hsurj : Function.Surjective φ := by
    intro t
    refine ⟨∑ β : B, t β • ⟨fun i => f β.1 i, hwB β⟩, ?_⟩
    rw [map_sum]
    funext β'
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφ]
    rw [Finset.sum_eq_single β']
    · rw [complex_sign_to_zmod2 β'.1 β'.1 (hB1 _ β'.2), complex_sign_to_zmod2 β'.1 (π β'.1) (etale_lifting_3 _ β'.2), if_pos rfl,
        if_neg (fun (h : π β'.1 = β'.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β'.2))]
      ring
    · intro β _ kernel_nonzero
      rw [complex_sign_to_zmod2 β.1 β'.1 (hB1 _ β'.2), complex_sign_to_zmod2 β.1 (π β'.1) (etale_lifting_3 _ β'.2),
        if_neg (fun h => kernel_nonzero (Subtype.ext h).symm),
        if_neg (fun (h : π β'.1 = β.1) => (hB β'.1 β'.2).2.2 (by rw [h]; exact β.2))]
      ring
    · intro h
      exact absurd (Finset.mem_univ β') h
  have h_reg_cond : ∀ i, (finrank L (bounded_element_submodule L (valuation_weighted_by_neg_min n (y i))) : ℤ) =
      n * (property_closed_under_division L (y i)).derivation_negativity_degree + 1 - genus_2 L (S.K i) := by
    intro i
    obtain ⟨_, _, hd⟩ := existence_of_negative_valuation_place hC (hy i)
    have hg : 2 * genus_2 L (S.K i) ≤ n :=
      le_trans (Finset.single_le_sum (f := fun j => 2 * genus_2 L (S.K j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) (le_trans (Nat.le_add_left _ _) hn)
    have hg' : (2 * genus_2 L (S.K i) : ℤ) ≤ n := by exact_mod_cast hg
    have quadratic_form_real_part_nonnegativity : (0 : ℤ) ≤ n := by positivity
    rw [hC.finrank_degree L (S.K i) _ (by rw [degree_of_weighted_valuation hC (hy0 i)]; nlinarith), degree_of_weighted_valuation hC (hy0 i)]
  have hsum : (finrank L W : ℤ) =
      n * ∑ i, (property_closed_under_division L (y i)).derivation_negativity_degree + S.n - ∑ i, (genus_2 L (S.K i) : ℤ) := by
    rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
    simp only [h_reg_cond]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    simp [galois_frame_structure.n]
  refine ⟨(LinearMap.ker φ).map W.subtype, ?_, ?_, ?_⟩
  · exact Submodule.finiteDimensional_of_le (Submodule.map_subtype_le _ _)
  · intro q
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(h_int_structure _).1 w.2, fun β hβ => ?_⟩
      have h := congrFun (LinearMap.mem_ker.1 hw) ⟨β, hβ⟩
      rw [hφ] at h
      exact sub_eq_zero.1 h
    · rintro ⟨h1, h2⟩
      refine ⟨⟨q, (h_int_structure q).2 h1⟩, LinearMap.mem_ker.2 (funext fun β => ?_), rfl⟩
      rw [hφ]
      exact sub_eq_zero.2 (h2 β.1 β.2)
  · have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hrn
    rw [Submodule.finrank_map_subtype_eq]
    have h := congrArg (Nat.cast : ℕ → ℤ) hrn
    push_cast at h ⊢
    linarith

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
