import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace scheme_prop_o_instance

theorem valuation_subring_mul_nonunit {K : Type} [Field K] (A : ValuationSubring K) {x y : K} (hx : x ∈ A)
    (hy : y ∈ A.nonunits) : x * y ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  have hx' := (A.valuation_le_one_iff x).2 hx
  calc A.valuation x * A.valuation y ≤ 1 * A.valuation y := by gcongr
    _ < 1 := by rwa [one_mul]

theorem comap_nonunit_iff {K L : Type} [Field K] [Field L] (f : K →+* L) (V : ValuationSubring L)
    (x : K) : x ∈ (V.comap f).nonunits ↔ f x ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem nonunit_complement_is_inverse_in_ring {K : Type} [Field K] (A : ValuationSubring K) {x : K}
    (hx : x ∉ A.nonunits) : x ≠ 0 ∧ x⁻¹ ∈ A := by
  rw [ValuationSubring.mem_nonunits_iff_or] at hx
  push Not at hx
  exact hx

theorem hensel_lemma_existence {F K : Type} [Field F] [Field K] [Algebra F dual_algebraic_closure_Q] [Algebra dual_algebraic_closure_Q K] [Algebra F K]
    [IsScalarTower F dual_algebraic_closure_Q K] (O : ValuationSubring F) (V : ValuationSubring K)
    (hV : ∀ a : O, algebraMap F K a ∈ V) (b : K) (hb : b ∈ V) (p : Polynomial O) (hp : p.Monic)
    (hpb : p.eval₂ ((algebraMap F K).comp O.subtype) b ∈ V.nonunits) :
    ∃ a : dual_algebraic_closure_Q, b - algebraMap dual_algebraic_closure_Q K a ∈ V.nonunits := by
  set q := p.map ((algebraMap F dual_algebraic_closure_Q).comp O.subtype) with hq
  have hqm : q.Monic := hp.map _
  have hcomp : (algebraMap dual_algebraic_closure_Q K).comp ((algebraMap F dual_algebraic_closure_Q).comp O.subtype) =
      (algebraMap F K).comp O.subtype := by
    ext a; simp [IsScalarTower.algebraMap_apply F dual_algebraic_closure_Q K]
  have hsplit : q = (q.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm
  have heval : p.eval₂ ((algebraMap F K).comp O.subtype) b =
      (q.roots.map fun r => b - algebraMap dual_algebraic_closure_Q K r).prod := by
    rw [← hcomp, ← Polynomial.eval₂_map, ← hq]
    conv_lhs => rw [hsplit]
    rw [Polynomial.eval₂_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _
    simp
  have bounded_integral_power_and_root : ∀ r ∈ q.roots, algebraMap dual_algebraic_closure_Q K r ∈ V := by
    intro r hr
    have hr0 : q.eval r = 0 := (Polynomial.mem_roots hqm.ne_zero).1 hr
    let φ : O →+* V := ((algebraMap F K).comp O.subtype).codRestrict V.toSubring hV
    have hint : IsIntegral V (algebraMap dual_algebraic_closure_Q K r) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have : (algebraMap V K).comp φ = (algebraMap F K).comp O.subtype := by
        ext a; rfl
      rw [this, ← hcomp, ← Polynomial.eval₂_map, ← hq]
      have h2 := Polynomial.hom_eval₂ q (RingHom.id dual_algebraic_closure_Q) (algebraMap dual_algebraic_closure_Q K) r
      rw [RingHom.comp_id] at h2
      rw [← h2]
      change algebraMap dual_algebraic_closure_Q K (q.eval r) = 0
      simp [hr0]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hy]; exact y.2
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have house_one_le_one_house_function_and_theta_polynomials : V.valuation (q.roots.map fun r => b - algebraMap dual_algebraic_closure_Q K r).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hmem : b - algebraMap dual_algebraic_closure_Q K r ∈ V := V.sub_mem hb (bounded_integral_power_and_root r hr)
    have hle := (V.valuation_le_one_iff _).2 hmem
    have hnl : ¬ V.valuation (b - algebraMap dual_algebraic_closure_Q K r) < 1 := by
      rw [← ValuationSubring.mem_nonunits_iff]; exact kernel_nonzero r
    exact le_antisymm hle (not_lt.1 hnl)
  rw [heval, ValuationSubring.mem_nonunits_iff, house_one_le_one_house_function_and_theta_polynomials] at hpb
  exact lt_irrefl _ hpb


section basis

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)

theorem linear_combination_div_in_ball {w N : ℕ} {G : Fin N → K} (hG : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G) (c : Fin N → O) (i : Fin n) :
    (∑ j, ((c j : O) : F) • G j) / θ i ^ w ∈ B i :=
  (hG.2.2 (fun j => (c j : F))).1 (fun j => (c j).2) i

theorem single_element_div_in_ball {w N : ℕ} {G : Fin N → K} (hG : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G) (j : Fin N)
    (i : Fin n) : G j / θ i ^ w ∈ B i := by
  have h := linear_combination_div_in_ball O d B θ hG (Pi.single j 1) i
  have hs : ∑ k, (((Pi.single j 1 : Fin N → O) k : O) : F) • G k = G j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rwa [hs] at h

theorem map_finset_sum_mul {N : ℕ} (G : Fin N → K) (γ : Matrix (Fin N) (Fin N) F) (c : Fin N → F) :
    ∑ j, c j • ∑ k, γ j k • G k = ∑ k, (Matrix.vecMul c γ) k • G k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_comm

theorem vecMul_matrix_over_O_stays_in_O {N : ℕ} (γ : Matrix (Fin N) (Fin N) O) (c : Fin N → F)
    (hc : ∀ j, c j ∈ O) (k : Fin N) : Matrix.vecMul c (γ.map (↑)) k ∈ O := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  exact O.sum_mem fun j _ => O.mul_mem _ _ (hc j) (γ j k).2

theorem invertible_matrix_preserves_property_valuation_subring_hensel {w N : ℕ} {G : Fin N → K} (hG : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G)
    (γ : Matrix (Fin N) (Fin N) O) (hγ : IsUnit γ.det) :
    dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w (fun j => ∑ k, ((γ j k : O) : F) • G k) := by
  set set_matrix_gamma : Matrix (Fin N) (Fin N) F := γ.map (↑) with h_in_subfield
  set h_main_result_11 : Matrix (Fin N) (Fin N) F := γ⁻¹.map (↑) with h_det_eq_6
  have is_unit_preserved_under_ring_map : ∀ M M' : Matrix (Fin N) (Fin N) O,
      (M * M').map (fun x : O => (x : F)) = M.map (↑) * M'.map (↑) := fun M M' =>
    Matrix.map_mul (f := O.subtype)
  have h1 : set_matrix_gamma * h_main_result_11 = 1 := by
    rw [h_in_subfield, h_det_eq_6, ← is_unit_preserved_under_ring_map, Matrix.mul_nonsing_inv _ hγ]; simp
  have h2 : h_main_result_11 * set_matrix_gamma = 1 := by
    rw [h_in_subfield, h_det_eq_6, ← is_unit_preserved_under_ring_map, Matrix.nonsing_inv_mul _ hγ]; simp
  have hsum : ∀ c : Fin N → F, ∑ j, c j • (fun j => ∑ k, ((γ j k : O) : F) • G k) j =
      ∑ k, (Matrix.vecMul c set_matrix_gamma) k • G k := fun c => map_finset_sum_mul G set_matrix_gamma c
  have h_rk_apply : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c set_matrix_gamma) h_main_result_11 = c := by
    intro c; rw [Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  have h_mul_vec_inv : ∀ c : Fin N → F, Matrix.vecMul (Matrix.vecMul c h_main_result_11) set_matrix_gamma = c := by
    intro c; rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  have h_deformation : ∀ φ, φ ∈ Submodule.span F (Set.range G) ↔
      φ ∈ Submodule.span F (Set.range fun j => ∑ k, ((γ j k : O) : F) • G k) := by
    intro φ
    rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨Matrix.vecMul b h_main_result_11, by rw [hsum, h_mul_vec_inv]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨Matrix.vecMul c set_matrix_gamma, (hsum c).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [hsum] at hc
    have h0 := Fintype.linearIndependent_iff.1 hG.1 _ hc
    have : Matrix.vecMul c set_matrix_gamma = 0 := funext h0
    intro j
    rw [← h_rk_apply c, this, Matrix.zero_vecMul]; rfl
  · intro φ
    rw [hG.2.1 φ, h_deformation]
  · intro a
    rw [hsum, ← hG.2.2]
    constructor
    · intro ha k; exact vecMul_matrix_over_O_stays_in_O O γ a ha k
    · intro ha j
      rw [← h_rk_apply a]
      exact vecMul_matrix_over_O_stays_in_O O γ⁻¹ _ ha j

end basis


section lam

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (d : Derivation F K K) {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K)
  (ch : ValuationSubring K → Fin n)

def lam {N : ℕ} (G : Fin N → K) (w : ℕ) : Submodule O (Fin N → O) where
  carrier := {c | divisibility_at_point O d B θ ch (fun i => (∑ k, ((c k : O) : F) • G k) / θ i ^ w)}
  add_mem' := by
    intro c c' hc hc' W hW hs
    have h1 := hc W hW hs
    have h2 := hc' W hW hs
    simp only [Pi.add_apply]
    push_cast
    simp only [add_smul, Finset.sum_add_distrib, add_div]
    exact W.nonunits.add_mem h1 h2
  zero_mem' := by
    intro W _ _
    simp
  smul_mem' := by
    intro c x hx W hW hs
    have h1 := hx W hW hs
    have heq : (∑ k, (((c • x) k : O) : F) • G k) / θ (ch W) ^ w =
        algebraMap F K c * ((∑ k, ((x k : O) : F) • G k) / θ (ch W) ^ w) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [mul_smul, ← Finset.smul_sum]
      rw [Algebra.smul_def, mul_div_assoc]
    simp only at h1 ⊢
    rw [heq]
    exact valuation_subring_mul_nonunit W ((hW c).2 c.2) h1

theorem exists_truncated_family_with_property (normalized_cross_term : eigenbasis_span_condition) {ν N w : ℕ} (hA : atlas_condition O d B θ ch ν)
    {G : Fin N → K} (hG : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G) :
    ∃ G' : Fin N → K, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G' ∧
      ∀ j : Fin N, ν ≤ j → divisibility_at_point O d B θ ch (fun i => G' j / θ i ^ w) := by
  obtain ⟨γ, hγ, height_bound_bilinear⟩ := normalized_cross_term O N ν (lam O d B θ ch G w) (by
    intro h
    obtain ⟨a, hu, frame_derivative_formula⟩ := hA.count (fun k i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w)
      (fun k i => linear_combination_div_in_ball O d B θ hG (h k) i)
    refine ⟨a, hu, ?_⟩
    change divisibility_at_point O d B θ ch (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w)
    have heq : (fun i => (∑ j, (((∑ k, a k • h k) j : O) : F) • G j) / θ i ^ w) =
        ∑ k, a k • (fun i => (∑ j, ((h k j : O) : F) • G j) / θ i ^ w) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, Finset.sum_div,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show algebraMap O K (a x) = algebraMap F K (a x) from rfl]
      ring
    rw [heq]; exact frame_derivative_formula)
  exact ⟨_, invertible_matrix_preserves_property_valuation_subring_hensel O d B θ hG γ hγ, fun j hj => height_bound_bilinear j hj⟩

end lam

theorem span_algebraMap_composition {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F dual_algebraic_closure_Q] [Algebra K₀ K]
    [Algebra dual_algebraic_closure_Q K] [Algebra F K₀] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F dual_algebraic_closure_Q K]
    {N : ℕ} (G : Fin N → K₀) :
    Submodule.span dual_algebraic_closure_Q (algebraMap K₀ K '' (Submodule.span F (Set.range G) : Set K₀)) =
      Submodule.span dual_algebraic_closure_Q (Set.range (algebraMap K₀ K ∘ G)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have : algebraMap K₀ K (c j • G j) = algebraMap F dual_algebraic_closure_Q (c j) • algebraMap K₀ K (G j) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨G j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩

end scheme_prop_o_instance
theorem scheme_prop_o_instance : scheme_prop_o := by
  intro h_extra_83 h_intro_var_32 normalized_cross_term h_eval_result h_subalgebra_le h_field_3 F K₀ _ _ _ _ h_le_hi K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O n ν
    B θ ch hg hO h_intro_var_49 hA
  have h_cover_11 : O ≠ ⊤ := by
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.maximalIdeal.ne_bot
    have hlt : l (algebraMap (𝓞 F) F x) < 1 := by
      rw [← NumberField.FinitePlace.norm_embedding_eq]
      exact (NumberField.FinitePlace.norm_lt_one_iff_mem F l.maximalIdeal x).2 hxm
    have hy0 : algebraMap (𝓞 F) F x ≠ 0 := fun h =>
      hx0 (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    have hpos : 0 < l (algebraMap (𝓞 F) F x) := NumberField.FinitePlace.pos_iff.2 hy0
    intro htop
    have hmem : (algebraMap (𝓞 F) F x)⁻¹ ∈ O := htop ▸ ValuationSubring.mem_top _
    have hle := (hO _).1 hmem
    rw [map_inv₀] at hle
    have := (one_lt_inv₀ hpos).2 hlt
    linarith
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hx
    have h1 := hD t
    rw [ht, X.hD] at h1
    simp at h1
  have hB : ∀ w, ∃ G : Fin (dim (reduced_basis_valuation.genus_2 dual_algebraic_closure_Q K) w) → K₀,
      (2 ≤ w → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ w G) ∧
      (2 ≤ w → ∀ j : Fin (dim (reduced_basis_valuation.genus_2 dual_algebraic_closure_Q K) w), ν ≤ j →
        divisibility_at_point O d B θ ch (fun i => G j / θ i ^ w)) := by
    intro w
    by_cases hw : 2 ≤ w
    · obtain ⟨e, he, h_deformation⟩ := (h_subalgebra_le F K₀ h_le_hi K X d hadj hx hD w).2.2 hw hg
      obtain ⟨G, hG⟩ := h_intro_var_32 F K₀ h_le_hi O d h_cover_11 hd n ν B θ ch hA w _ e he h_deformation
      obtain ⟨G', hG', h_homogeneous_in_set⟩ := scheme_prop_o_instance.exists_truncated_family_with_property O d B θ ch normalized_cross_term hA hG
      exact ⟨G', fun _ => hG', fun _ => h_homogeneous_in_set⟩
    · exact ⟨0, fun h => absurd h hw, fun h => absurd h hw⟩
  choose rank_bound_condition_rank_bound_group_action approx_comap_prop using hB
  choose theta_shifted_by_characteristic h_continuous_4 using fun i => h_eval_result F K₀ h_le_hi O d h_cover_11 hd (B i) (θ i) (hA.patch i)
  refine ⟨fun w j => algebraMap K₀ K (rank_bound_condition_rank_bound_group_action w j),
    (Finset.univ.biUnion theta_shifted_by_characteristic).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (h_intro_var_49 _).2 ⟨_, rfl⟩⟩
    rw [(h_subalgebra_le F K₀ h_le_hi K X d hadj hx hD w).1]
    have h_set_eq_singleton : {φ | is_wth_power_form d w φ} = (Submodule.span F (Set.range (rank_bound_condition_rank_bound_group_action w)) : Set K₀) := by
      ext φ; exact ((approx_comap_prop w).1 hw).2.1 φ
    rw [h_set_eq_singleton, scheme_prop_o_instance.span_algebraMap_composition]; rfl
  intro v frame_derivative_formula
  have h_val_psi_iff : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (frame_derivative_formula a).trans (hO a).symm
  refine ⟨fun w hw a U imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer => h_field_3 F K₀ h_le_hi K X d hadj hx hD O n B θ h_cover_11 hA.patch w _ (rank_bound_condition_rank_bound_group_action w)
    ((approx_comap_prop w).1 hw) v h_val_psi_iff a U imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with h_span
  have h_mem_iff_4 : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have h_height_bound_33 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F dual_algebraic_closure_Q K, hV]; exact h_val_psi_iff a
  have alg_map_in_oval : weighted_homogeneous_support_condition O W := by
    intro a; rw [h_mem_iff_4, ← IsScalarTower.algebraMap_apply]; exact h_height_bound_33 a
  set i := ch W with hi
  have h_wronskian_vanish : (B i : Set K₀) ⊆ W := hA.cover W alg_map_in_oval
  have P := hA.patch i
  obtain ⟨c, s_comp_c_eq, u, hθ⟩ := P.log W h_wronskian_vanish
  have h_kernel_nonzero_5 : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have theta_ne_zero : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have g_not_in_ideal : ∀ w, 2 ≤ w → ∀ j, rank_bound_condition_rank_bound_group_action w j / θ i ^ w ∈ B i := fun w hw j =>
    scheme_prop_o_instance.single_element_div_in_ball O d B θ ((approx_comap_prop w).1 hw) j i
  have is_unit_preserved_under_ring_map : ∀ w j, algebraMap K₀ K (rank_bound_condition_rank_bound_group_action w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (rank_bound_condition_rank_bound_group_action w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), theta_ne_zero,
    ⟨algebraMap K₀ K c, (h_mem_iff_4 c).1 s_comp_c_eq, algebraMap K₀ K u, by rw [pow_one]; exact h_kernel_nonzero_5⟩, ?_, ?_⟩
  · intro w hw j
    rw [is_unit_preserved_under_ring_map]; exact (h_mem_iff_4 _).1 (h_wronskian_vanish (g_not_in_ideal w hw j))
  intro hT
  have h_witness_153 : W ∉ theta_shifted_by_characteristic i := by
    intro h_surj_5
    apply hT
    have h_set_eq_singleton : {φ ∈ V | C.is_fixed F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, h_intro_var_49]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (h_mem_iff_4 f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(h_mem_iff_4 f).1 hf, f, rfl⟩
    rw [h_set_eq_singleton]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h_surj_5⟩, rfl⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := h_continuous_4 i W h_witness_153 alg_map_in_oval h_wronskian_vanish
  have box_extension_bound : ∀ b ∈ B i, ∃ a : dual_algebraic_closure_Q, algebraMap K₀ K b - algebraMap dual_algebraic_closure_Q K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, pm_intertwining, hpb⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat b hb
    refine scheme_prop_o_instance.hensel_lemma_existence O V (fun a => (h_height_bound_33 a).2 a.2) _ ((h_mem_iff_4 b).1 (h_wronskian_vanish hb)) p pm_intertwining ?_
    rw [h_span, scheme_prop_o_instance.comap_nonunit_iff] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := box_extension_bound _ (g_not_in_ideal w hw j)
    exact ⟨a, by rw [is_unit_preserved_under_ring_map]; exact ha⟩
  have h_good_set_prop : algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j) =
      algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← is_unit_preserved_under_ring_map, div_mul_cancel₀ _ (pow_ne_zero _ theta_ne_zero)]
  have hq : algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) ∈ V := (h_mem_iff_4 _).1 (h_wronskian_vanish (g_not_in_ideal 2 le_rfl j))
  by_cases h_extra_43 : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have h_homogeneous_in_set : rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2 ∈ W.nonunits := (approx_comap_prop 2).2 le_rfl j hj W alg_map_in_oval h_extra_43
    rw [h_span, scheme_prop_o_instance.comap_nonunit_iff] at h_homogeneous_in_set
    have h2 := scheme_prop_o_instance.valuation_subring_mul_nonunit V (V.pow_mem ((h_mem_iff_4 c).1 s_comp_c_eq) 2) h_homogeneous_in_set
    refine ⟨algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [h_good_set_prop, h_kernel_nonzero_5]; ring
  ·
    push Not at h_extra_43
    obtain ⟨b, hb, number_field_height_bound_main⟩ := h_extra_43
    obtain ⟨a, ha⟩ := box_extension_bound b hb
    set u' := algebraMap K₀ K b - algebraMap dual_algebraic_closure_Q K a with hu'
    have h_dual_deriv_3 : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [h_span, scheme_prop_o_instance.comap_nonunit_iff] at number_field_height_bound_main
    obtain ⟨hs0, h_inv_in_b⟩ := scheme_prop_o_instance.nonunit_complement_is_inverse_in_ring V number_field_height_bound_main
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, h_dual_deriv_3]
    have h_deriv_ne_zero_2 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply h_deriv_ne_zero_2; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact scheme_prop_o_instance.valuation_subring_mul_nonunit V h_inv_in_b ha
    have h_theta_2 : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := scheme_prop_o_instance.valuation_subring_mul_nonunit V hq hc'
    have h2 := scheme_prop_o_instance.valuation_subring_mul_nonunit V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [h_good_set_prop, h_theta_2]; ring

end bounded_height_framework.scheme_height_bounds.Scheme
