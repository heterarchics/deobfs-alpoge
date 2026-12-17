import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2
import Proofs.norm_valuation_module_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.norm_valuation_module_bounds

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
  {t : Ω} {X : Frame Ω F} {b : ring_hom_data L t} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}

theorem val_zero_valuation_algebraic_properties_3 (k : bounded_height_framework.scheme_height_bounds.main_prop_structure) (hB : transcendental_extension_setup L t) (hM : full_reduction_structure_axioms X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    {β : S.dependent_pair_type} {x : valuation_subring_data_reduced_basis_valuation Ω F} (hx : M.Over x β) : x.upper_tail_sup 0 (q * M.gen X β ^ 2) := by
  by_cases hp : q * M.gen X β ^ 2 = 0
  · exact Or.inl hp
  have h0 : q ≠ 0 := fun h => hp (by rw [h, zero_mul])
  have hg := (k.form.gen_val_props L Ω F t hB X b S M hM.pre β 2 q).2.2.1 h0 x hx
  have hR := (k.def_X.valuation_ring_membership Ω F ((2 : ℤ) • X.K + 0) q).1 hq x
  rw [x.iff_le_valuation h0] at hR
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at hR
  rw [x.iff_le_valuation hp]
  simp only [zpow_ofNat] at hg
  rw [hg]
  linarith

theorem one_relation_implies_mem (k : bounded_height_framework.scheme_height_bounds.main_prop_structure) (hB : transcendental_extension_setup L t) (hM : full_reduction_structure_axioms X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    (hn : frame_sup_norm_reduced_basis_valuation X 2 b.1 q ≤ 1) (β : S.dependent_pair_type) : q * M.gen X β ^ 2 ∈ M.computable_with_exp_bound β := by
  have hc := (k.form.frame_sup_norm_reduced_basis_valuation L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2
  have hg := k.form.gen_val_props L Ω F t hB X b S M hM.pre β 2 q
  simp only [zpow_ofNat] at hg
  rw [hc] at hn
  refine ⟨fun x hx => val_zero_valuation_algebraic_properties_3 k hB hM hq hx, ?_, ?_⟩
  · rw [hg.1]
    exact (Finset.le_sup (f := fun i => M.minimal_bound_implies_main X 2 i q) (Finset.mem_univ _)).trans hn
  · rw [hg.2.1]
    exact (Finset.le_sup (f := fun i => M.minimal_bound_implies_main X 2 i q) (Finset.mem_univ _)).trans hn

omit [Algebra L Ω] in
theorem one_in_module (k : bounded_height_framework.scheme_height_bounds.main_prop_structure) (β : S.dependent_pair_type) : (1 : F) ∈ M.computable_with_exp_bound β := by
  refine ⟨fun x _ => ?_, by rw [map_one], by rw [map_one]⟩
  have := x.zero_algebraMap k.def_X.trivial_on_base (1 : Ω)
  rwa [map_one] at this

omit [Algebra L Ω] in
theorem module_closed_under_subtraction (k : bounded_height_framework.scheme_height_bounds.main_prop_structure) {β : S.dependent_pair_type} {a a' : F} (ha : a ∈ M.computable_with_exp_bound β) (ha' : a' ∈ M.computable_with_exp_bound β) :
    a - a' ∈ M.computable_with_exp_bound β :=
  ⟨fun x hx => x.val_sub_valuation_algebraic_properties_3 k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio k.def_X.multiplicative_to_additive_valuation (ha.1 x hx) (ha'.1 x hx),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.1 ha'.2.1),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.2 ha'.2.2)⟩

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem valuation_bound_of_module_element (hM : full_reduction_structure_axioms X b.1 M) {β : S.dependent_pair_type} {a : F} (ha : a ∈ M.computable_with_exp_bound β) {x : valuation_subring_data_reduced_basis_valuation Ω F}
    (hx : M.Over x β) : b.1 (x.val a) ≤ 1 := by
  have h := (hM.value β a ha).2 x hx
  have e : x.val a = (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) + algebraMap L Ω (β.2.val (M.red β.1 a)) := by
    ring
  rw [e]
  exact (b.1.map_add _ _).trans (max_le h.le (b.b_algebraMap_le_one _))

theorem val_sum_on_A (k : bounded_height_framework.scheme_height_bounds.main_prop_structure) (hB : transcendental_extension_setup L t) (hM : full_reduction_structure_axioms X b.1 M) {β : S.dependent_pair_type} {x : valuation_subring_data_reduced_basis_valuation Ω F}
    (hx : M.Over x β) {ι : Type} (s : Finset ι) (a : ι → Ω) (q : ι → F) (hq : ∀ i, q i ∈ X.R 2 0) :
    x.val ((∑ i ∈ s, a i • q i) * M.gen X β ^ 2) = ∑ i ∈ s, a i * x.val (q i * M.gen X β ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, zero_mul, Finset.sum_empty]
    exact (x.val_eq_zero_iff_nonunit k.def_X (Or.inl rfl)).2 (Or.inl rfl)
  | insert j s hj ih =>
    have hs : ∑ i ∈ s, a i • q i ∈ X.R 2 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq i)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mul,
      x.val_add_height_bound_valuation_framework k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio k.def_X.multiplicative_to_additive_valuation k.def_X.trivial_on_base k.def_X.val_residue_approx
        (val_zero_valuation_algebraic_properties_3 k hB hM (Submodule.smul_mem _ _ (hq j)) hx) (val_zero_valuation_algebraic_properties_3 k hB hM hs hx), ih, smul_mul_assoc,
      x.smul_fst_commutes k.def_X _ (val_zero_valuation_algebraic_properties_3 k hB hM (hq j) hx)]

theorem energy_vector (k : bounded_height_framework.scheme_height_bounds.main_prop_structure) (hB : transcendental_extension_setup L t) (hM : full_reduction_structure_axioms X b.1 M) {P : Finset S.dependent_pair_type}
    (hP : bounded_height_framework.scheme_height_bounds.good_model_structure_scheme_height_bounds X b.1 M P) (hfin : Module.Finite Ω (X.R 2 0)) :
    reduced_basis_valuation.has_orthogonal_basis b.1 (frame_sup_norm_reduced_basis_valuation X 2 b.1) (X.R 2 0) := by
  obtain ⟨i₀⟩ := S.pos
  have := k.def_X.infinitely_many_valuations_2 L (S.K i₀)
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i₀)))
  have hD : X.D (M.z i₀) ≠ 0 := by
    intro hD
    obtain ⟨s₃, -, -, complex_sign_to_zmod2⟩ := hP.gen ⟨i₀, P₀⟩
    have hg := (k.form.gen_val_props L Ω F t hB X b S M hM.pre ⟨i₀, P₀⟩ 3 s₃).1
    have h0 : M.minimal_bound_implies_main X 3 i₀ s₃ = 0 := by simp [reduction_problem_data.minimal_bound_implies_main, hD]
    simp only [zpow_ofNat] at hg
    rw [h0, Valuation.zero_iff] at hg
    apply complex_sign_to_zmod2
    rw [hg, (hM.extend_valuation_zero _ 0 (by simp)).2 (by simp)]
    exact (P₀.val_eq_zero_iff_nonunit k.def_X (Or.inl rfl)).2 (Or.inl rfl)
  have hs : (fun i => (X.D (M.z i) ^ (2 : ℤ))⁻¹) ≠ 0 := by
    intro h
    have := congrFun h i₀
    simp [hD] at this
  refine (hM.dim _ (X.R 2 0) hs hfin).congr fun q hq => ?_
  rw [(k.form.frame_sup_norm_reduced_basis_valuation L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2]
  simp [reduction_problem_data.minimal_bound_implies_main, div_eq_mul_inv]

theorem tensor_val_log_bound (k : bounded_height_framework.scheme_height_bounds.main_prop_structure) (hB : transcendental_extension_setup L t) (hM : full_reduction_structure_axioms X b.1 M)
    (h_det_bound_2 : reduced_basis_valuation.has_orthogonal_basis b.1 (frame_sup_norm_reduced_basis_valuation X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.dependent_pair_type}
    {x : valuation_subring_data_reduced_basis_valuation Ω F} (hx : M.Over x β) : b.1 (x.val (q * M.gen X β ^ 2)) ≤ frame_sup_norm_reduced_basis_valuation X 2 b.1 q := by
  obtain ⟨r, f, hs, hf⟩ := h_det_bound_2
  have hfR : ∀ i, f i ∈ X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨a, rfl⟩ := orthogonal_basis.basis_image_in_span q (hs ▸ hq)
  rw [val_sum_on_A k hB hM hx _ a f hfR, hf]
  refine b.1.map_sum_le fun i _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right zero_le ?_).trans (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i))
  exact valuation_bound_of_module_element hM (one_relation_implies_mem k hB hM (hfR i) (hf.apply i).le β) hx

theorem prime_at_least_two (k : bounded_height_framework.scheme_height_bounds.main_prop_structure) (hB : transcendental_extension_setup L t) (hM : full_reduction_structure_axioms X b.1 M)
    (h_det_bound_2 : reduced_basis_valuation.has_orthogonal_basis b.1 (frame_sup_norm_reduced_basis_valuation X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.dependent_pair_type}
    {x x' : valuation_subring_data_reduced_basis_valuation Ω F} (hx : M.Over x β) (hx' : M.Over x' β) :
    b.1 (x.val (q * M.gen X β ^ 2) + x'.val (q * M.gen X β ^ 2)) ≤ frame_sup_norm_reduced_basis_valuation X 2 b.1 q :=
  (b.1.map_add _ _).trans (max_le (tensor_val_log_bound k hB hM h_det_bound_2 hq hx) (tensor_val_log_bound k hB hM h_det_bound_2 hq hx'))

theorem of_option (k : bounded_height_framework.scheme_height_bounds.main_prop_structure) (hB : transcendental_extension_setup L t) (hM : full_reduction_structure_axioms X b.1 M) {P : Finset S.dependent_pair_type}
    (hP : bounded_height_framework.scheme_height_bounds.good_model_structure_scheme_height_bounds X b.1 M P) : ∀ β ∈ P, S.H_dominates_image β ∉ P := by
  intro β hβ hβ'
  obtain ⟨φ, hφ, hn, frame_derivative_formula⟩ := hP.free β hβ
  have extended_node_to_base : β ∈ S.count_in_N := hP.sub hβ
  have kernel_nonzero : S.H_dominates_image β ≠ β := by
    unfold galois_frame_structure.count_in_N at extended_node_to_base
    exact (Set.Finite.mem_toFinset _).1 extended_node_to_base
  have h1 := frame_derivative_formula β hβ
  have h2 := frame_derivative_formula (S.H_dominates_image β) hβ'
  simp only [↓reduceIte] at h1
  simp only [kernel_nonzero, ↓reduceIte] at h2
  rw [(k.model.cond_reduced_basis_2 L Ω F t hB X b S M hM.pre β extended_node_to_base).1, neg_sq] at h2
  have h3 := hM.red_residue_map_compat b.2.1 (one_relation_implies_mem k hB hM hφ hn β)
  rw [h1, h2] at h3
  exact one_ne_zero h3

theorem quotient_module_positive_finite_rank (k : bounded_height_framework.scheme_height_bounds.main_prop_structure) (hg : 2 ≤ genus_2 Ω F) : 0 < finrank Ω (X.R 2 0) := by
  have h0 : (0 : divisor_data Ω F).degree_2 = 0 := by simp [divisor_data.degree_2]
  have hK := k.def_X.rank_formula_3 Ω F X
  have hd := k.def_X.finrank_degree Ω F ((2 : ℤ) • X.K + 0) (by
    rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, hK, h0]
    have : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
    linarith)
  have hR : (finrank Ω (X.R 2 0) : ℤ) = _ := hd
  rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, hK, h0] at hR
  have : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
  have : (0 : ℤ) < finrank Ω (X.R 2 0) := by rw [hR]; linarith
  exact_mod_cast this

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.norm_valuation_module_bounds
