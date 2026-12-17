import Mathlib
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.irreducible_topology_properties
import Background.ideal_sheaf_conditions_2

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution.open_immersion_smooth_transfer

abbrev ideal_sheaf_data_for_all_schemes := ∀ X : Scheme.{u}, Closeds ↥X → X.IdealSheafData

structure specialization_pair_data (W : Scheme.{u}) where
  S1 : Set ↥W
  kth_power_subalgebra_galois_action : Set ↥W
  w_element : ↥W
  case_split_max_value : ↥W
  pt : ↥W
  is_closed_s1 : IsClosed S1
  is_closed : IsClosed kth_power_subalgebra_galois_action
  is_irreducible_4 : IsIrreducible S1
  is_irreducible_3 : IsIrreducible kth_power_subalgebra_galois_action
  is_generic_point_3 : IsGenericPoint w_element S1
  is_generic_point : IsGenericPoint case_split_max_value kth_power_subalgebra_galois_action
  pt_in_s1 : pt ∈ S1
  pt_in_triangulation : pt ∈ kth_power_subalgebra_galois_action

def ideal_sheaf_agree_at_point {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) : Prop :=
  ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι

theorem ideal_sheaf_agree_at_point_iff {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) :
    ideal_sheaf_agree_at_point I J x ↔ ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι := Iff.rfl

theorem ideal_sheaf_agree_symm {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W}
    (h : ideal_sheaf_agree_at_point I J x) : ideal_sheaf_agree_at_point J I x := by
  obtain ⟨U, hU, q_exists⟩ := h
  exact ⟨U, hU, q_exists.symm⟩

structure valuation_axioms_open_immersion_smooth_transfer_2 (V : ideal_sheaf_data_for_all_schemes.{u}) : Prop where
  valuation_axiom_7 : ∀ (W : Scheme.{u}) (U : W.Opens) (I J : W.IdealSheafData)
      (y : ↥(U.toScheme)), ideal_sheaf_agree_at_point I J (U.ι.base y) →
      ideal_sheaf_agree_at_point (I.comap U.ι) (J.comap U.ι) y
  valuation_axiom_5 : ∀ (W : Scheme.{u}) (I J K : W.IdealSheafData) (x : ↥W),
      ideal_sheaf_agree_at_point I J x → ideal_sheaf_agree_at_point J K x → ideal_sheaf_agree_at_point I K x
  comap_mul : ∀ (W X : Scheme.{u}) (f : X ⟶ W) (I J : W.IdealSheafData),
      (I * J).comap f = I.comap f * J.comap f
  base_comp : ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X),
      (f ≫ g).base x = g.base (f.base x)
  isClosed_support : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      IsClosed (I.support : Set ↥W)
  valuation_axiom : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Topology.IsClosedEmbedding ⇑I.subschemeι.base
  is_embedding : ∀ (W : Scheme.{u}) (U : W.Opens), Topology.IsEmbedding ⇑U.ι.base
  opens_is_open : ∀ (W : Scheme.{u}) (U : W.Opens), IsOpen (U : Set ↥W)
  smooth_comap_ideal_sheaf_stalk_eq : ∀ (W : Scheme.{u}) (U : W.Opens) (I : W.IdealSheafData)
      (y : ↥(U.toScheme)), ideal_sheaf_order (I.comap U.ι) y = ideal_sheaf_order I (U.ι.base y)
  valuation_axiom_4 : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
      ideal_sheaf_agree_at_point I J x → ideal_sheaf_order I x = ideal_sheaf_order J x
  valuation_axiom_3 : ∀ (k : Type u) [Field k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (D : (U.toScheme).IdealSheafData),
      ideal_sheaf_smooth_over_field (U.ι ≫ p) D →
      ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
        IsGenericPoint y (T : Set ↥(D.subscheme)) →
        (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
        ideal_sheaf_order (V D.subscheme T) y = 1
  range_ι : ∀ (W : Scheme.{u}) (U : W.Opens), Set.range ⇑U.ι.base = (U : Set ↥W)
  range_subschemeι : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Set.range ⇑I.subschemeι.base = (I.support : Set ↥W)
  support_mul : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData),
      ((I * J).support : Set ↥W) = (I.support : Set ↥W) ∪ (J.support : Set ↥W)
  open_imm_val_axiom : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      gen_generic_preservation I →
      ∀ T ∈ irreducibleComponents ↥W, ¬ T ⊆ (I.support : Set ↥W)
  closed_set_prop : ∀ (W : Scheme.{u}) (T : Closeds ↥W),
      ((V W T).support : Set ↥W) = (T : Set ↥W)
  top_mul : ∀ (W : Scheme.{u}) (I : W.IdealSheafData), (⊤ : W.IdealSheafData) * I = I
  valuation_axiom_2 : ∀ (W : Scheme.{u}) (I : W.IdealSheafData) (U : W.Opens)
      (D : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (T' : Closeds ↥(D.subscheme))
      (y : ↥(D.subscheme)),
      (T' : Set ↥(D.subscheme)) = (D.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
      (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (D.support : Set ↥(U.toScheme)) →
      ideal_sheaf_agree_at_point I (V W T) ((D.subschemeι ≫ U.ι).base y) →
      ideal_sheaf_agree_at_point ((I.comap U.ι).comap D.subschemeι) (V D.subscheme T') y
  valuation_axiom_8 : ∀ (W : Scheme.{u}) (T : Closeds ↥W) (U : W.Opens)
      (T' : Closeds ↥(U.toScheme)),
      (T' : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      (V W T).comap U.ι = V U.toScheme T'

theorem agree_implies_same_support {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W} (h : ideal_sheaf_agree_at_point I J x) :
    x ∈ (I.support : Set ↥W) ↔ x ∈ (J.support : Set ↥W) := by
  have h1 := hV.valuation_axiom_4 W I J x h
  constructor
  · intro hx
    have hx' : (1 : ℕ∞) ≤ ideal_sheaf_order I x := (multiplicity_pos_iff_support I x).2 hx
    refine (multiplicity_pos_iff_support J x).1 ?_
    rw [← h1]
    exact hx'
  · intro hx
    have hx' : (1 : ℕ∞) ≤ ideal_sheaf_order J x := (multiplicity_pos_iff_support J x).2 hx
    refine (multiplicity_pos_iff_support I x).1 ?_
    rw [h1]
    exact hx'

def nonarchimedean_coefficient_bounds (V : ideal_sheaf_data_for_all_schemes.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (_p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ C : specialization_pair_data W, m = 1 → C.S1 ⊆ (Z.support : Set ↥W) →
    C.case_split_max_value ∉ (Z.support : Set ↥W) → C.w_element ∉ Mem → C.case_split_max_value ∉ Mem →
    ideal_sheaf_agree_at_point I (V W ⟨C.S1, C.is_closed_s1⟩) C.w_element → ideal_sheaf_order I C.w_element = 1 →
    C.case_split_max_value ∈ (I.support : Set ↥W) → False

def valuation_nonmembership_alias (V : ideal_sheaf_data_for_all_schemes.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  nonarchimedean_coefficient_bounds V W p N μ Mem Z

theorem valuation_nonmembership_iff (V : ideal_sheaf_data_for_all_schemes.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) :
    valuation_nonmembership_alias V W p N μ Mem Z ↔ nonarchimedean_coefficient_bounds V W p N μ Mem Z := Iff.rfl

theorem subscheme_composition_is_inducing {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) :
    Topology.IsInducing ⇑(D.subschemeι ≫ U.ι).base := by
  have h1 : Topology.IsInducing ⇑D.subschemeι.base :=
    (hV.valuation_axiom U.toScheme D).toIsEmbedding.toIsInducing
  have h2 : Topology.IsInducing ⇑U.ι.base := (hV.is_embedding W U).toIsInducing
  have h_sum_elim_eq : ⇑(D.subschemeι ≫ U.ι).base = ⇑U.ι.base ∘ ⇑D.subschemeι.base := by
    funext y
    exact hV.base_comp _ _ _ D.subschemeι U.ι y
  rw [h_sum_elim_eq]
  exact h2.comp h1

theorem generic_point_lifts_through_subscheme {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (ξ : ↥W) (hξ : IsGenericPoint ξ T) (y : ↥(D.subscheme))
    (hy : (D.subschemeι ≫ U.ι).base y = ξ) :
    IsGenericPoint y ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  isInducing_generic_point_preimage (subscheme_composition_is_inducing hV W U D) hξ hy

theorem preimage_of_closed_is_closed {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : IsClosed T) :
    IsClosed ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  hT.preimage (subscheme_composition_is_inducing hV W U D).continuous

theorem point_lifts_to_subscheme {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : U.ι.base ⁻¹' T ⊆ (D.support : Set ↥(U.toScheme)))
    (x : ↥W) (hxU : x ∈ (U : Set ↥W)) (h_prod_ne_zero : x ∈ T) :
    ∃ y : ↥(D.subscheme), (D.subschemeι ≫ U.ι).base y = x := by
  have hx : x ∈ Set.range ⇑U.ι.base := by
    rw [hV.range_ι W U]
    exact hxU
  obtain ⟨y₀, hy₀⟩ := hx
  have h_mem_iunion_3 : y₀ ∈ (D.support : Set ↥(U.toScheme)) := by
    refine hT ?_
    have h' : U.ι.base y₀ ∈ T := by
      rw [hy₀]
      exact h_prod_ne_zero
    exact h'
  have h_in_range : y₀ ∈ Set.range ⇑D.subschemeι.base := by
    rw [hV.range_subschemeι U.toScheme D]
    exact h_mem_iunion_3
  obtain ⟨y, hy⟩ := h_in_range
  refine ⟨y, ?_⟩
  rw [hV.base_comp _ _ _ D.subschemeι U.ι y, hy, hy₀]

theorem support_containment_contradiction {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    (W : Scheme.{u}) (N Z : W.IdealSheafData) (C : specialization_pair_data W) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData)
    (h_pt_in_u : C.pt ∈ (U : Set ↥W)) (c_pt_in_z_support : C.pt ∈ (Z.support : Set ↥W))
    (h_restricted_prod : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (nat_le_mul_height : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hopen : IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (h_not_in_support_3 : C.case_split_max_value ∉ (Z.support : Set ↥W))
    (h_max_value_in_support : C.case_split_max_value ∈ (N.support : Set ↥W)) : False := by
  have center_ideal_open : IsOpen ((U : Set ↥W)) := hV.opens_is_open W U
  have h_in_open_set : C.case_split_max_value ∈ (U : Set ↥W) :=
    (C.is_generic_point.mem_open_set_iff center_ideal_open).mpr ⟨C.pt, C.pt_in_triangulation, h_pt_in_u⟩
  have h_morphism_eval : ⇑U.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← comap_support_equals_preimage]
    exact h_restricted_prod
  have h_support_cast : ⇑U.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← comap_support_equals_preimage]
    exact nat_le_mul_height
  obtain ⟨residual_vector, hy0⟩ := point_lifts_to_subscheme hV W U H (Z.support : Set ↥W) h_morphism_eval C.pt h_pt_in_u c_pt_in_z_support
  obtain ⟨y2, hy2⟩ := point_lifts_to_subscheme hV W U H (N.support : Set ↥W) h_support_cast C.case_split_max_value h_in_open_set h_max_value_in_support
  have h_sober : IsGenericPoint y2 ((H.subschemeι ≫ U.ι).base ⁻¹' C.kth_power_subalgebra_galois_action) :=
    generic_point_lifts_through_subscheme hV W U H C.kth_power_subalgebra_galois_action C.case_split_max_value C.is_generic_point y2 hy2
  have integral_in_a : IsClosed (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) :=
    (hV.isClosed_support U.toScheme (Z.comap U.ι)).preimage
      (hV.valuation_axiom U.toScheme H).continuous
  have hA : IsClopen (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) := ⟨integral_in_a, hopen⟩
  have hirr : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.kth_power_subalgebra_galois_action) := by
    rw [← h_sober.def]
    exact isIrreducible_singleton.closure
  have residual_in_preimage : residual_vector ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
    rw [comap_support_equals_preimage]
    show U.ι.base (H.subschemeι.base residual_vector) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H.subschemeι U.ι residual_vector, hy0]
    exact c_pt_in_z_support
  have h_residual_mem : residual_vector ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.kth_power_subalgebra_galois_action := by
    show (H.subschemeι ≫ U.ι).base residual_vector ∈ C.kth_power_subalgebra_galois_action
    rw [hy0]
    exact C.pt_in_triangulation
  have hsub := hirr.isPreirreducible.isPreconnected.subset_isClopen hA ⟨residual_vector, h_residual_mem, residual_in_preimage⟩
  have h_y2_in_support : y2 ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) :=
    hsub h_sober.mem
  apply h_not_in_support_3
  rw [comap_support_equals_preimage] at h_y2_in_support
  have h' : U.ι.base (H.subschemeι.base y2) ∈ (Z.support : Set ↥W) := h_y2_in_support
  rw [← hV.base_comp _ _ _ H.subschemeι U.ι y2, hy2] at h'
  exact h'

private theorem nonmembership_from_support_subset {V : ideal_sheaf_data_for_all_schemes.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : (Z.support : Set ↥W) ⊆ Mem) :
    nonarchimedean_coefficient_bounds V W p I m Mem Z := by
  intro C _ hS1 _ h_bound_50 _ _ _ _
  exact h_bound_50 (h (hS1 C.is_generic_point_3.mem))

private theorem nonmembership_for_large_m {V : ideal_sheaf_data_for_all_schemes.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (hm : 2 ≤ m) :
    nonarchimedean_coefficient_bounds V W p I m Mem Z := by
  intro _ hm1 _ _ _ _ _ _ _
  omega

private theorem nonmembership_multiplicative_induction {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (h_mu_bound_2 : m ≤ μ)
    (morphism_evaluation_at_points : (Z.support : Set ↥W) ⊆ ideal_sheaf_vanishing_set N μ)
    (ih : nonarchimedean_coefficient_bounds V W p N μ Mem Z) : nonarchimedean_coefficient_bounds V W p I m Mem Z := by
  intro C hm1 hS1 h_not_in_support_3 h_bound_50 h_hypothesis_3 h_log_height_bound_16 add_order_eq_n_2 h_last_hyp_3
  have h_w_in_s1 : C.w_element ∈ C.S1 := C.is_generic_point_3.mem
  have hM1 : C.w_element ∉ (M.support : Set ↥W) := fun hh => h_bound_50 (hM hh)
  have hM2 : C.case_split_max_value ∉ (M.support : Set ↥W) := fun hh => h_hypothesis_3 (hM hh)
  obtain ⟨Uc, opens_condition, comap_top_2⟩ : ∃ Uc : W.Opens, C.w_element ∈ Uc ∧ M.comap Uc.ι = ⊤ :=
    ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, hM1,
      ideal_sheaf_comap_disjoint_support_is_top M _ disjoint_compl_left⟩
  have ideal_sheaf_agrees : ideal_sheaf_agree_at_point I N C.w_element :=
    ⟨Uc, opens_condition, by rw [hI, hV.comap_mul, comap_top_2, hV.top_mul]⟩
  have hAN : ideal_sheaf_agree_at_point N (V W ⟨C.S1, C.is_closed_s1⟩) C.w_element :=
    hV.valuation_axiom_5 W N I (V W ⟨C.S1, C.is_closed_s1⟩) C.w_element (ideal_sheaf_agree_symm ideal_sheaf_agrees) h_log_height_bound_16
  have omega1_relation : ideal_sheaf_order M C.w_element = 0 := (multiplicity_zero_iff_not_support M C.w_element).2 hM1
  have hle : ideal_sheaf_order N C.w_element ≤ 1 := by
    have h2 := ideal_sheaf_order_mul_le_add M N C.w_element
    rw [omega1_relation, zero_add, ← hI, add_order_eq_n_2] at h2
    exact h2
  have mu_eq_one : (μ : ℕ∞) ≤ ideal_sheaf_order N C.w_element := (ideal_sheaf_vanishing_set_mem N μ C.w_element).1 (morphism_evaluation_at_points (hS1 h_w_in_s1))
  have mu_upper_bound : μ ≤ 1 := by exact_mod_cast le_trans mu_eq_one hle
  have hμ1 : μ = 1 := by omega
  have ideal_sheaf_order_eq_one : ideal_sheaf_order N C.w_element = 1 := by
    refine le_antisymm hle ?_
    rw [hμ1] at mu_eq_one
    exact_mod_cast mu_eq_one
  have case_split_in_support : C.case_split_max_value ∈ (N.support : Set ↥W) := by
    rw [hI, hV.support_mul] at h_last_hyp_3
    rcases (Set.mem_union _ _ _).1 h_last_hyp_3 with h' | h'
    · exact absurd h' hM2
    · exact h'
  exact ih C hμ1 hS1 h_not_in_support_3 h_bound_50 h_hypothesis_3 hAN ideal_sheaf_order_eq_one case_split_in_support

private theorem base_case_contradiction_single_open {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U₀ : W.Opens) (C : specialization_pair_data W) (h_pt_in_u : C.pt ∈ (U₀ : Set ↥W))
    (key : nonarchimedean_coefficient_bounds V U₀.toScheme (U₀.ι ≫ p) (I.comap U₀.ι) m (⇑U₀.ι.base ⁻¹' Mem)
      (Z.comap U₀.ι))
    (hm1 : m = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (h_not_in_support_3 : C.case_split_max_value ∉ (Z.support : Set ↥W))
    (h_bound_50 : C.w_element ∉ Mem) (h_hypothesis_3 : C.case_split_max_value ∉ Mem)
    (h_log_height_bound_16 : ideal_sheaf_agree_at_point I (V W ⟨C.S1, C.is_closed_s1⟩) C.w_element) (add_order_eq_n_2 : ideal_sheaf_order I C.w_element = 1)
    (h_last_hyp_3 : C.case_split_max_value ∈ (I.support : Set ↥W)) : False := by
  have center_ideal_open : IsOpen ((U₀ : Set ↥W)) := hV.opens_is_open W U₀
  have h_mem_set : C.w_element ∈ (U₀ : Set ↥W) :=
    (C.is_generic_point_3.mem_open_set_iff center_ideal_open).mpr ⟨C.pt, C.pt_in_s1, h_pt_in_u⟩
  have h_in_open_set : C.case_split_max_value ∈ (U₀ : Set ↥W) :=
    (C.is_generic_point.mem_open_set_iff center_ideal_open).mpr ⟨C.pt, C.pt_in_triangulation, h_pt_in_u⟩
  have hrange : Set.range ⇑U₀.ι.base = (U₀ : Set ↥W) := hV.range_ι W U₀
  obtain ⟨x1, hx1⟩ : ∃ y, U₀.ι.base y = C.w_element := by
    rw [← Set.mem_range, hrange]; exact h_mem_set
  obtain ⟨C0prime_lower_bound, hx2⟩ : ∃ y, U₀.ι.base y = C.case_split_max_value := by
    rw [← Set.mem_range, hrange]; exact h_in_open_set
  obtain ⟨x0, hx0⟩ : ∃ y, U₀.ι.base y = C.pt := by
    rw [← Set.mem_range, hrange]; exact h_pt_in_u
  have hcont : Continuous ⇑U₀.ι.base := (hV.is_embedding W U₀).continuous
  have hg1 : IsGenericPoint x1 (⇑U₀.ι.base ⁻¹' C.S1) :=
    isInducing_generic_point_preimage (hV.is_embedding W U₀).toIsInducing C.is_generic_point_3 hx1
  have hg2 : IsGenericPoint C0prime_lower_bound (⇑U₀.ι.base ⁻¹' C.kth_power_subalgebra_galois_action) :=
    isInducing_generic_point_preimage (hV.is_embedding W U₀).toIsInducing C.is_generic_point hx2
  refine key
    { S1 := ⇑U₀.ι.base ⁻¹' C.S1
      kth_power_subalgebra_galois_action := ⇑U₀.ι.base ⁻¹' C.kth_power_subalgebra_galois_action
      w_element := x1
      case_split_max_value := C0prime_lower_bound
      pt := x0
      is_closed_s1 := C.is_closed_s1.preimage hcont
      is_closed := C.is_closed.preimage hcont
      is_irreducible_4 := by
        rw [← hg1.def]
        exact isIrreducible_singleton.closure
      is_irreducible_3 := by
        rw [← hg2.def]
        exact isIrreducible_singleton.closure
      is_generic_point_3 := hg1
      is_generic_point := hg2
      pt_in_s1 := by
        show U₀.ι.base x0 ∈ C.S1
        rw [hx0]; exact C.pt_in_s1
      pt_in_triangulation := by
        show U₀.ι.base x0 ∈ C.kth_power_subalgebra_galois_action
        rw [hx0]; exact C.pt_in_triangulation }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [comap_support_equals_preimage]
    exact Set.preimage_mono hS1
  · rw [comap_support_equals_preimage]
    intro hcon
    apply h_not_in_support_3
    have h' : U₀.ι.base C0prime_lower_bound ∈ (Z.support : Set ↥W) := hcon
    rwa [hx2] at h'
  · intro hcon
    apply h_bound_50
    have h' : U₀.ι.base x1 ∈ Mem := hcon
    rwa [hx1] at h'
  · intro hcon
    apply h_hypothesis_3
    have h' : U₀.ι.base C0prime_lower_bound ∈ Mem := hcon
    rwa [hx2] at h'
  · have h1 : ideal_sheaf_agree_at_point I (V W ⟨C.S1, C.is_closed_s1⟩) (U₀.ι.base x1) := by
      rw [hx1]; exact h_log_height_bound_16
    have h2 := hV.valuation_axiom_7 W U₀ I (V W ⟨C.S1, C.is_closed_s1⟩) x1 h1
    rw [hV.valuation_axiom_8 W ⟨C.S1, C.is_closed_s1⟩ U₀
      ⟨⇑U₀.ι.base ⁻¹' C.S1, C.is_closed_s1.preimage hcont⟩ rfl] at h2
    exact h2
  · show ideal_sheaf_order (I.comap U₀.ι) x1 = 1
    rw [hV.smooth_comap_ideal_sheaf_stalk_eq W U₀ I x1, hx1]
    exact add_order_eq_n_2
  · show C0prime_lower_bound ∈ ((I.comap U₀.ι).support : Set ↥(U₀.toScheme))
    rw [comap_support_equals_preimage]
    show U₀.ι.base C0prime_lower_bound ∈ (I.support : Set ↥W)
    rw [hx2]
    exact h_last_hyp_3

private theorem local_to_global_gluing {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      nonarchimedean_coefficient_bounds V (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    nonarchimedean_coefficient_bounds V W p I m Mem Z := by
  intro C hm1 hS1 h_not_in_support_3 h_bound_50 h_hypothesis_3 h_log_height_bound_16 add_order_eq_n_2 h_last_hyp_3
  have hz : C.pt ∈ Z.support := hS1 C.pt_in_s1
  exact base_case_contradiction_single_open hV (U C.pt hz) C (hU C.pt hz) (ih C.pt hz) hm1 hS1 h_not_in_support_3
    h_bound_50 h_hypothesis_3 h_log_height_bound_16 add_order_eq_n_2 h_last_hyp_3

private theorem base_case_contradiction_with_subscheme {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (C : specialization_pair_data W) (U₀ : W.Opens) (H₀ : (U₀.toScheme).IdealSheafData)
    (geometric_sum_divisibility : (H₀.subscheme).IdealSheafData)
    (h_pt_in_u : C.pt ∈ (U₀ : Set ↥W))
    (hH : ideal_sheaf_smooth_over_field (U₀.ι ≫ p) H₀)
    (nat_le_mul_height : ((N.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (h_restricted_prod : ((Z.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (hcomp : gen_generic_preservation geometric_sum_divisibility)
    (hloc : ∀ x : ↥(H₀.subscheme), (H₀.subschemeι ≫ U₀.ι).base x ∉ Mem →
      ∃ V' : (H₀.subscheme).Opens, x ∈ V' ∧
        geometric_sum_divisibility.comap V'.ι = ((N.comap U₀.ι).comap H₀.subschemeι).comap V'.ι)
    (key : nonarchimedean_coefficient_bounds V H₀.subscheme (H₀.subschemeι ≫ (U₀.ι ≫ p)) geometric_sum_divisibility μ
      (⇑(H₀.subschemeι ≫ U₀.ι).base ⁻¹' Mem) ((Z.comap U₀.ι).comap H₀.subschemeι))
    (hm1 : μ = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (h_not_in_support_3 : C.case_split_max_value ∉ (Z.support : Set ↥W))
    (h_bound_50 : C.w_element ∉ Mem) (h_hypothesis_3 : C.case_split_max_value ∉ Mem)
    (h_log_height_bound_16 : ideal_sheaf_agree_at_point N (V W ⟨C.S1, C.is_closed_s1⟩) C.w_element) (ideal_sheaf_bounded : ideal_sheaf_order N C.w_element = 1)
    (h_max_value_in_support : C.case_split_max_value ∈ (N.support : Set ↥W)) : False := by
  have c_pt_in_z_support : C.pt ∈ (Z.support : Set ↥W) := hS1 C.pt_in_s1
  have center_ideal_open : IsOpen ((U₀ : Set ↥W)) := hV.opens_is_open W U₀
  have h_mem_set : C.w_element ∈ (U₀ : Set ↥W) :=
    (C.is_generic_point_3.mem_open_set_iff center_ideal_open).mpr ⟨C.pt, C.pt_in_s1, h_pt_in_u⟩
  have h_in_open_set : C.case_split_max_value ∈ (U₀ : Set ↥W) :=
    (C.is_generic_point.mem_open_set_iff center_ideal_open).mpr ⟨C.pt, C.pt_in_triangulation, h_pt_in_u⟩
  have h_morphism_eval : ⇑U₀.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← comap_support_equals_preimage]
    exact h_restricted_prod
  have h_support_cast : ⇑U₀.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← comap_support_equals_preimage]
    exact nat_le_mul_height
  obtain ⟨parameter_y_at_least_one, hy1⟩ := point_lifts_to_subscheme hV W U₀ H₀ (Z.support : Set ↥W) h_morphism_eval C.w_element h_mem_set
    (hS1 C.is_generic_point_3.mem)
  obtain ⟨residual_vector, hy0⟩ := point_lifts_to_subscheme hV W U₀ H₀ (Z.support : Set ↥W) h_morphism_eval C.pt h_pt_in_u c_pt_in_z_support
  obtain ⟨y2, hy2⟩ := point_lifts_to_subscheme hV W U₀ H₀ (N.support : Set ↥W) h_support_cast C.case_split_max_value h_in_open_set
    h_max_value_in_support
  have h_span_relation_cone : IsGenericPoint parameter_y_at_least_one ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    generic_point_lifts_through_subscheme hV W U₀ H₀ C.S1 C.w_element C.is_generic_point_3 parameter_y_at_least_one hy1
  have h_sober : IsGenericPoint y2 ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.kth_power_subalgebra_galois_action) :=
    generic_point_lifts_through_subscheme hV W U₀ H₀ C.kth_power_subalgebra_galois_action C.case_split_max_value C.is_generic_point y2 hy2
  have obtain_result_11 : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    preimage_of_closed_is_closed hV W U₀ H₀ C.S1 C.is_closed_s1
  have h_final_bound : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.kth_power_subalgebra_galois_action) :=
    preimage_of_closed_is_closed hV W U₀ H₀ C.kth_power_subalgebra_galois_action C.is_closed
  have hA1 : ideal_sheaf_agree_at_point geometric_sum_divisibility ((N.comap U₀.ι).comap H₀.subschemeι) parameter_y_at_least_one := by
    refine hloc parameter_y_at_least_one ?_
    rw [hy1]
    exact h_bound_50
  have hA2 : ideal_sheaf_agree_at_point ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, obtain_result_11⟩) parameter_y_at_least_one := by
    refine hV.valuation_axiom_2 W N U₀ H₀ ⟨C.S1, C.is_closed_s1⟩
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, obtain_result_11⟩ parameter_y_at_least_one rfl ?_ ?_
    · exact fun a ha => h_morphism_eval (Set.preimage_mono hS1 ha)
    · rw [hy1]
      exact h_log_height_bound_16
  have coeff_map_2 : ideal_sheaf_agree_at_point geometric_sum_divisibility (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, obtain_result_11⟩) parameter_y_at_least_one :=
    hV.valuation_axiom_5 H₀.subscheme geometric_sum_divisibility ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, obtain_result_11⟩) parameter_y_at_least_one hA1 hA2
  have h_param_in_support : parameter_y_at_least_one ∈ (geometric_sum_divisibility.support : Set ↥(H₀.subscheme)) := by
    refine (agree_implies_same_support hV coeff_map_2).2 ?_
    rw [hV.closed_set_prop]
    exact h_span_relation_cone.mem
  have h_not_in_preimage : ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) ∉
      irreducibleComponents ↥(H₀.subscheme) := by
    intro hmem
    refine hV.open_imm_val_axiom H₀.subscheme geometric_sum_divisibility hcomp _ hmem ?_
    rw [← h_span_relation_cone.def]
    exact (hV.isClosed_support H₀.subscheme geometric_sum_divisibility).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr h_param_in_support)
  have ideal_sheaf_order_one : ideal_sheaf_order (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, obtain_result_11⟩) parameter_y_at_least_one = 1 :=
    hV.valuation_axiom_3 k W p U₀ H₀ hH
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, obtain_result_11⟩ parameter_y_at_least_one h_span_relation_cone h_not_in_preimage
  have h_house_bound_10 : ideal_sheaf_order geometric_sum_divisibility parameter_y_at_least_one = 1 := by
    rw [hV.valuation_axiom_4 H₀.subscheme geometric_sum_divisibility
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, obtain_result_11⟩) parameter_y_at_least_one coeff_map_2]
    exact ideal_sheaf_order_one
  have h_sheaf_agree_2 : ideal_sheaf_agree_at_point geometric_sum_divisibility ((N.comap U₀.ι).comap H₀.subschemeι) y2 := by
    refine hloc y2 ?_
    rw [hy2]
    exact h_hypothesis_3
  have h_y2_mem : y2 ∈ (geometric_sum_divisibility.support : Set ↥(H₀.subscheme)) := by
    refine (agree_implies_same_support hV h_sheaf_agree_2).2 ?_
    rw [comap_support_equals_preimage, comap_support_equals_preimage]
    show U₀.ι.base (H₀.subschemeι.base y2) ∈ (N.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2]
    exact h_max_value_in_support
  refine key
    { S1 := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1
      kth_power_subalgebra_galois_action := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.kth_power_subalgebra_galois_action
      w_element := parameter_y_at_least_one
      case_split_max_value := y2
      pt := residual_vector
      is_closed_s1 := obtain_result_11
      is_closed := h_final_bound
      is_irreducible_4 := by
        rw [← h_span_relation_cone.def]
        exact isIrreducible_singleton.closure
      is_irreducible_3 := by
        rw [← h_sober.def]
        exact isIrreducible_singleton.closure
      is_generic_point_3 := h_span_relation_cone
      is_generic_point := h_sober
      pt_in_s1 := by
        show (H₀.subschemeι ≫ U₀.ι).base residual_vector ∈ C.S1
        rw [hy0]; exact C.pt_in_s1
      pt_in_triangulation := by
        show (H₀.subschemeι ≫ U₀.ι).base residual_vector ∈ C.kth_power_subalgebra_galois_action
        rw [hy0]; exact C.pt_in_triangulation }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [comap_support_equals_preimage, comap_support_equals_preimage]
    intro a ha
    show U₀.ι.base (H₀.subschemeι.base a) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι a]
    exact hS1 ha
  · rw [comap_support_equals_preimage, comap_support_equals_preimage]
    intro hcon
    apply h_not_in_support_3
    have h' : U₀.ι.base (H₀.subschemeι.base y2) ∈ (Z.support : Set ↥W) := hcon
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2] at h'
    exact h'
  · intro hcon
    apply h_bound_50
    have h' : (H₀.subschemeι ≫ U₀.ι).base parameter_y_at_least_one ∈ Mem := hcon
    rwa [hy1] at h'
  · intro hcon
    apply h_hypothesis_3
    have h' : (H₀.subschemeι ≫ U₀.ι).base y2 ∈ Mem := hcon
    rwa [hy2] at h'
  · exact coeff_map_2
  · exact h_house_bound_10
  · exact h_y2_mem

private theorem local_to_global_with_subscheme_gluing {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), ((U z hz).toScheme).IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), ideal_sheaf_smooth_over_field ((U z hz).ι ≫ p) (H z hz))
    (nat_le_mul_height : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (h_restricted_prod : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (((H z hz)).subscheme).IdealSheafData)
    (h_j_eq_none : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme))))
    (h_ideal_sheaf_7 : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : ((H z hz).subscheme).IdealSheafData),
      J z hz = some geometric_sum_divisibility → gen_generic_preservation geometric_sum_divisibility)
    (ideal_sheaf_data_3 : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : ((H z hz).subscheme).IdealSheafData),
      J z hz = some geometric_sum_divisibility → ∀ x : ↥((H z hz).subscheme),
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V' : ((H z hz).subscheme).Opens, x ∈ V' ∧
          geometric_sum_divisibility.comap V'.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V'.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : ((H z hz).subscheme).IdealSheafData),
      J z hz = some geometric_sum_divisibility →
      nonarchimedean_coefficient_bounds V ((H z hz).subscheme) ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) geometric_sum_divisibility μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    nonarchimedean_coefficient_bounds V W p N μ Mem Z := by
  intro C hm1 hS1 h_not_in_support_3 h_bound_50 h_hypothesis_3 h_log_height_bound_16 add_order_eq_n_2 h_max_value_in_support
  have hz : C.pt ∈ Z.support := hS1 C.pt_in_s1
  have c_pt_in_z_support : C.pt ∈ (Z.support : Set ↥W) := hS1 C.pt_in_s1
  rcases h_period_domain_exists : J C.pt hz with _ | geometric_sum_divisibility
  · exact support_containment_contradiction hV W N Z C (U C.pt hz) (H C.pt hz) (hU C.pt hz) c_pt_in_z_support
      (h_restricted_prod C.pt hz) (nat_le_mul_height C.pt hz) (h_j_eq_none C.pt hz h_period_domain_exists) h_not_in_support_3 h_max_value_in_support
  · exact base_case_contradiction_with_subscheme hV C (U C.pt hz) (H C.pt hz) geometric_sum_divisibility (hU C.pt hz) (hH C.pt hz)
      (nat_le_mul_height C.pt hz) (h_restricted_prod C.pt hz) (h_ideal_sheaf_7 C.pt hz geometric_sum_divisibility h_period_domain_exists) (ideal_sheaf_data_3 C.pt hz geometric_sum_divisibility h_period_domain_exists)
      (ih C.pt hz geometric_sum_divisibility h_period_domain_exists) hm1 hS1 h_not_in_support_3 h_bound_50 h_hypothesis_3 h_log_height_bound_16 add_order_eq_n_2 h_max_value_in_support

theorem implies_open_immersion_smooth_transfer_2 {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : ideal_sheaf_relation W p I m Mem Z) : nonarchimedean_coefficient_bounds V W p I m Mem Z := by
  refine ideal_sheaf_relation.rec
    (motive_1 := fun W' p' I' m' mem_set_x Z' _ => nonarchimedean_coefficient_bounds V W' p' I' m' mem_set_x Z')
    (motive_2 := fun W' p' N' μ' mem_set_x Z' _ => nonarchimedean_coefficient_bounds V W' p' N' μ' mem_set_x Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' mem_set_x Z' hmem
    exact nonmembership_from_support_subset I' m' hmem
  · intro W' p' I' m' mem_set_x Z' hm
    exact nonmembership_for_large_m I' m' hm
  · intro W' p' I' m' mem_set_x Z' M' N' μ' hI' hM' h_mult_ideal_power hZ' h_extra_86 h_inductive_step_5
    exact nonmembership_multiplicative_induction hV M' N' μ' hI' hM' h_mult_ideal_power hZ' h_inductive_step_5
  · intro W' p' I' m' mem_set_x Z' U' hU' h_extra_86 h_inductive_step_5
    exact local_to_global_gluing hV U' hU' h_inductive_step_5
  · intro W' p' N' μ' mem_set_x Z' hmem
    exact nonmembership_from_support_subset N' μ' hmem
  · intro W' p' N' μ' mem_set_x Z' h_mu_bound_2
    exact nonmembership_for_large_m N' μ' h_mu_bound_2
  · intro W' p' N' μ' mem_set_x Z' U' hU' h_extra_86 h_inductive_step_5
    exact local_to_global_gluing hV U' hU' h_inductive_step_5
  · intro W' p' N' μ' mem_set_x Z' U' hU' H' h_apply_14 h_support_comap h_support_3 J' h_extra_71 h_j_bound h_last_hypothesis_4 h_param_33 h_inductive_step_5
    exact local_to_global_with_subscheme_gluing hV U' hU' H' h_apply_14 h_support_comap h_support_3 J' h_extra_71 h_j_bound h_last_hypothesis_4 h_inductive_step_5

theorem implies_open_immersion_smooth_transfer_3 {V : ideal_sheaf_data_for_all_schemes.{u}} (hV : valuation_axioms_open_immersion_smooth_transfer_2 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : ideal_sheaf_relation_aux W p N μ Mem Z) : valuation_nonmembership_alias V W p N μ Mem Z := by
  show nonarchimedean_coefficient_bounds V W p N μ Mem Z
  refine ideal_sheaf_relation_aux.rec
    (motive_1 := fun W' p' I' m' mem_set_x Z' _ => nonarchimedean_coefficient_bounds V W' p' I' m' mem_set_x Z')
    (motive_2 := fun W' p' N' μ' mem_set_x Z' _ => nonarchimedean_coefficient_bounds V W' p' N' μ' mem_set_x Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' mem_set_x Z' hmem
    exact nonmembership_from_support_subset I' m' hmem
  · intro W' p' I' m' mem_set_x Z' hm
    exact nonmembership_for_large_m I' m' hm
  · intro W' p' I' m' mem_set_x Z' M' N' μ' hI' hM' h_mult_ideal_power hZ' h_extra_86 h_inductive_step_5
    exact nonmembership_multiplicative_induction hV M' N' μ' hI' hM' h_mult_ideal_power hZ' h_inductive_step_5
  · intro W' p' I' m' mem_set_x Z' U' hU' h_extra_86 h_inductive_step_5
    exact local_to_global_gluing hV U' hU' h_inductive_step_5
  · intro W' p' N' μ' mem_set_x Z' hmem
    exact nonmembership_from_support_subset N' μ' hmem
  · intro W' p' N' μ' mem_set_x Z' h_mu_bound_2
    exact nonmembership_for_large_m N' μ' h_mu_bound_2
  · intro W' p' N' μ' mem_set_x Z' U' hU' h_extra_86 h_inductive_step_5
    exact local_to_global_gluing hV U' hU' h_inductive_step_5
  · intro W' p' N' μ' mem_set_x Z' U' hU' H' h_apply_14 h_support_comap h_support_3 J' h_extra_71 h_j_bound h_last_hypothesis_4 h_param_33 h_inductive_step_5
    exact local_to_global_with_subscheme_gluing hV U' hU' H' h_apply_14 h_support_comap h_support_3 J' h_extra_71 h_j_bound h_last_hypothesis_4 h_inductive_step_5

end ideal_sheaf_smooth_resolution.open_immersion_smooth_transfer
