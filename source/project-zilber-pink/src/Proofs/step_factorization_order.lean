module

public import Proofs.equivariant_matroid_action
public import Proofs.step_function_convolution_3
public import Proofs.riemann_sum_norm_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
open normed_smul_metric_space katet_metric_space

section Lattice
variable {L : Type*} [valued_complete_lattice L]

def step_factorization_property (z b : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem approximation_relation_holds (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : step_factorization_property (x.is_rat_trunc A) x := by
  intro a; rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]; split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem step_factorization_property.transitive_via {z b n n' : step_function_structure_entropy_decomposition_determinant L} (h : step_factorization_property z b) (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n')
    (hb : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' b) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' z := by
  intro a; obtain ⟨k₀, k₁, -⟩ := hn.sublattice_structure
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [k₁, k₀, hb t]

theorem step_comparison_implies_ordering {z z' : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level z z' A := by
  refine (h.equality_characterization A).2 fun a ha => ?_
  have c := h.is_compl ha
  rcases hA a with l | l
  · rw [inf_eq_left.2 l, sup_eq_left.2 inf_le_left]
  rw [inf_eq_right.2 l]
  refine (valued_lattice.antisymmetry_of_val (sup_le l inf_le_left) ?_).symm
  have m₁ := valued_lattice.val_add_modular (z.step a) (A ⊓ z'.step (-a))
  rw [← inf_assoc, inf_eq_left.2 l, c.inf_eq_bot, valued_complete_lattice.val_bot] at m₁
  have m₂ := valued_lattice.val_add_modular (z.step a) (z'.step (-a))
  rw [c.sup_eq_top, c.inf_eq_bot, valued_complete_lattice.val_bot] at m₂
  linarith [valued_lattice.val_add_modular A (z'.step (-a)), valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le_top : A ⊔ z'.step (-a) ≤ ⊤)]

theorem sup_convolution_step_bound {x : step_function_structure_entropy_decomposition_determinant L} {B : ℝ} (hx : step_function_structure_entropy_decomposition_determinant.bounded_support_step x B) (y : step_function_structure_entropy_decomposition_determinant L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  refine ⟨?_, step_function_structure_entropy_decomposition_determinant.inf_step_le_z_step (z := y.translate_step B) (fun a b => ?_) s⟩
  · have e := step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at e
  rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]; rcases le_or_gt a B with l | l
  · exact inf_le_right.trans (y.anti (by linarith))
  · rw [hx.high a l, bot_inf_eq]; exact bot_le

theorem equivalence_uniqueness_isometry_step_approximation {z z' w : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (hw : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z w) (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' w) :
    w = z' := h.of_stab hk h.between_self (Eq.trans hw.symm (Eq.symm h.symm))

theorem dist_eq_of_between_symm {b b' z z' : step_function_structure_entropy_decomposition_determinant L} (hb : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair b b') (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate b b' z')
    (h' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' b) : dist z' b' = dist z b := by
  have e₁ := (hb.bilinear_form_tau_equivalence z').1 h; have e₂ := (hz.bilinear_form_tau_equivalence b).1 h'
  obtain ⟨n₁, -, -⟩ := antipodal_properties hb; obtain ⟨n₂, -, -⟩ := antipodal_properties hz
  simp only [fin_sum_inclusion, dist_comm b, n₁, n₂] at e₁ e₂
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)

theorem smul_scaling_measure_minkowski_constructions_3 {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    (k • x).is_rat_trunc (k * A) = k • x.is_rat_trunc A := by
  have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hk, NNReal.coe_mul, div_le_iff₀ hk', neg_mul,
    mul_comm (A : ℝ)]
end Lattice

variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}

theorem step_factorization_property.isometry_preserves_dist_via_between (d : finite_strict_complete_distance.chain_transfer_class M N) {x b z : M.F} (h : step_factorization_property z b)
    (hx : fin_sum_inclusion (d.to_module_map x) (d.to_module_map b) ≤ fin_sum_inclusion x b) : fin_sum_inclusion (d.to_module_map x) (d.to_module_map z) = fin_sum_inclusion x z := by
  have l := step_function_structure_entropy_decomposition_determinant.norm_le_implies_eq _ _ _ hx
  rw [step_function_structure_entropy_decomposition_determinant.invariant_2, step_function_structure_entropy_decomposition_determinant.invariant_2, step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness x z (μ := step_function_structure_entropy_decomposition_determinant.joint_step_measure (d.to_module_map x) (d.to_module_map z)) fun s t => ?_]
  simp only [step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula, finite_strict_complete_distance.chain_transfer_class.step_eval_eq]; rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
  · simp only [d.quotient_top_decomposition, inf_top_eq]; exact d.length_preserved_by_graded Unit _
  · simp only [d.determinant_bot_eq_bot, inf_bot_eq, valued_complete_lattice.val_bot]
  have := congrArg (fun μ : Measure (ℝ × ℝ) => μ.real (Set.Ici s ×ˢ Set.Ici r)) l
  simp only [step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula] at this; exact this

theorem step_factorization_property.map_gen_x (d : finite_strict_complete_distance.chain_transfer_class M N) {b z : M.F} (h : step_factorization_property z b) :
    step_factorization_property (d.to_module_map z) (d.to_module_map b) := by
  intro a; simp only [finite_strict_complete_distance.chain_transfer_class.step_eval_eq]; rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [.inl (d.quotient_top_decomposition Unit), .inr (.inl d.determinant_bot_eq_bot), .inr (.inr ⟨t, rfl⟩)]

theorem isometry_preserves_eq_dist (d : finite_strict_complete_distance.chain_transfer_class M N) {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x')
    (e : fin_sum_inclusion (d.to_module_map x) (d.to_module_map x') ≤ fin_sum_inclusion x x') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map x) (d.to_module_map x') := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, ← inverse_isometry_additive_under_condition d e, h, d.determinant_zero]

section structure_equivalence_section_bundle_quotient
variable {c : finite_strict_complete_distance.chain_transfer_class M N} {V : M.F} {V' : N.F} (h : finite_strict_complete_distance.asymptotic_cone_structure c V V')
include h

theorem morphism_preserves_relations {x x' : M.F} (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x x' V) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map x) (c.to_module_map x') ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (c.to_module_map x) (c.to_module_map x') (c.to_module_map V) ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (c.to_module_map x) (c.to_module_map x') V' := by
  have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map x) (c.to_module_map x') := c.determinant_preserves_relation ho (h.lift_commute_and_matrix_identity (by
    rw [show x ⊞₂ x' = 0 from ho, inner_zero_right_normed_cone_structure_3, (ho.bilinear_form_tau_equivalence V).1 hk]))
  have k := (relation_triple_preserved_under_embedding c o hk).1
  have e₁ := (h.weight_inverse_exists.bilinear_form_tau_equivalence _).1 (h.transitive_via x); have e₂ := (h.weight_inverse_exists.bilinear_form_tau_equivalence _).1 (h.transitive_via x')
  have e₃ := (o.bilinear_form_tau_equivalence _).1 k
  refine ⟨o, k, (o.bilinear_form_tau_equivalence _).2 ?_⟩
  rw [hermitian_trace_form_symmetric (c.to_module_map V), hermitian_trace_form_symmetric (c.to_module_map V)] at e₃; rw [hermitian_trace_form_symmetric V', hermitian_trace_form_symmetric V']; linarith

theorem parallel_image_is_V_prime {W : M.F} (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V W) : c.to_module_map W = V' :=
  equivalence_uniqueness_isometry_step_approximation h.weight_inverse_exists (morphism_preserves_relations h ho ho.mirror_point_n).1 (h.transitive_via W)
end structure_equivalence_section_bundle_quotient

end entropy_decomposition_determinant.probabilistic_independence_bounds.isometry_step_approximation
