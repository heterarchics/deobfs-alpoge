import Proofs.harmonic_transfer_structure
import Proofs.phase_finite_order
import Proofs.theta_series_transformations

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open ring_automorphism_lifting.K Matrix Complex matrix_quadratic_forms multivariable_power_series_bounds bounded_height_framework.V.algebraic_independence_bounding

namespace twist_data_group_structure

variable {g M : ℕ} {δ : Type}

structure twist_data (g M : ℕ) (δ : Type) where
  sub : phase_map_structure_matrix_quadratic_forms_2 g M
  perm : Equiv.Perm δ
  phase : δ → ℂ
  root_of_unity_inner_product : ∀ j, phase j ^ (4 * M ^ 2) = 1

def twist_data.perm_preserves_agreement_sets (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : twist_data g M δ)
    (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ theta_series_zero_linear_term M Ω = c • t.sub.null W ∧
    ∀ j, Φ Ω j ^ 4 = c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4

def twist_data.twist_surjectivity (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (k : ℕ) (t : twist_data g M δ) : Prop :=
  (∀ Ω, symmetric_positive_definite_imaginary Ω → ∃ W, symmetric_positive_definite_imaginary W ∧ t.perm_preserves_agreement_sets Φ k Ω W) ∧ ∀ W, symmetric_positive_definite_imaginary W → ∃ Ω, symmetric_positive_definite_imaginary Ω ∧ t.perm_preserves_agreement_sets Φ k Ω W

def twist_data.branch_scalar (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ) (n : ℕ) (t : twist_data g M δ)
    (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) : ℂ :=
  (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4

def twist_data.Le_refl : twist_data g M δ :=
  ⟨⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩, Equiv.refl δ, fun _ => 1,
    fun _ => one_pow _⟩

def twist_data.trans (r s : twist_data g M δ) : twist_data g M δ :=
  ⟨⟨s.sub.map ∘ r.sub.map, fun b => r.sub.phase b * s.sub.phase (r.sub.map b), s.sub.surjective.comp r.sub.surjective,
    fun b => by rw [mul_pow, r.sub.root_of_unity_inner_product, s.sub.root_of_unity_inner_product, one_mul], fun χ h => s.sub.symmetric_approximation_existence _ (r.sub.symmetric_approximation_existence χ h)⟩,
    r.perm.trans s.perm, fun j => r.phase j * s.phase (r.perm j),
    fun j => by rw [mul_pow, r.root_of_unity_inner_product, s.root_of_unity_inner_product, one_mul]⟩

variable {Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ} {k : ℕ}

theorem twist_data.null_identity_eq (W : Matrix (Fin g) (Fin g) ℂ) :
    (twist_data.Le_refl : twist_data g M δ).sub.null W = theta_series_zero_linear_term M W :=
  funext fun _ => one_mul _

theorem twist_data.identity_satisfies_relation (Ω : Matrix (Fin g) (Fin g) ℂ) : (twist_data.Le_refl : twist_data g M δ).perm_preserves_agreement_sets Φ k Ω Ω :=
  ⟨1, one_ne_zero, by rw [twist_data.null_identity_eq, one_smul], fun j => by simp [twist_data.Le_refl]⟩

theorem twist_data.identity_satisfies_property_twist_data_group_structure : (twist_data.Le_refl : twist_data g M δ).twist_surjectivity Φ k :=
  ⟨fun Ω sym_implies => ⟨Ω, sym_implies, twist_data.identity_satisfies_relation Ω⟩, fun Ω sym_implies => ⟨Ω, sym_implies, twist_data.identity_satisfies_relation Ω⟩⟩

theorem twist_data.perm_preserves_agreement_sets.trans {r s : twist_data g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hr : r.perm_preserves_agreement_sets Φ k Ω W) (hs : s.perm_preserves_agreement_sets Φ k W Z) : (r.trans s).perm_preserves_agreement_sets Φ k Ω Z := by
  obtain ⟨c, c0, h₁, h₂⟩ := hr
  obtain ⟨d, d0, k₁, k₂⟩ := hs
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, fun j => ?_⟩
  · simp only [h₁, Pi.smul_apply, phase_map_structure_matrix_quadratic_forms_2.null, k₁, smul_eq_mul, Function.comp_apply, twist_data.trans]
    ring
  · rw [h₂ j, mul_pow _ (Φ W _), k₂]
    simp only [twist_data.trans, Equiv.trans_apply]
    ring

theorem exists_witness_for_transform (hΦ : phase_fourth_power_condition M Φ k) (T : symmetry_data_matrix_quadratic_forms_2 (Fin g)) :
    ∃ t : twist_data g M δ, ∀ Ω W κ, symmetric_positive_definite_imaginary Ω → symmetric_positive_definite_imaginary W → T.interchange_condition Ω W κ → t.perm_preserves_agreement_sets Φ k Ω W := by
  obtain ⟨s, π, ζ, hζ, h⟩ := hΦ T
  exact ⟨⟨s, π, ζ, hζ⟩, fun Ω W κ sym_implies hW hT => ⟨κ, hT.1, (h Ω W κ sym_implies hW hT).1, (h Ω W κ sym_implies hW hT).2⟩⟩

theorem exists_witness_for_transitive_gen (hΦ : phase_fourth_power_condition M Φ k) {Ω W : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω)
    (c : Relation.ReflTransGen matrix_quadratic_forms.matrix_reduction_relation Ω W) : ∃ t : twist_data g M δ, t.twist_surjectivity Φ k ∧ t.perm_preserves_agreement_sets Φ k Ω W := by
  induction c with
  | refl => exact ⟨twist_data.Le_refl, twist_data.identity_satisfies_property_twist_data_group_structure, twist_data.identity_satisfies_relation _⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := matrix_quadratic_forms.matrix_reduction_relation.exists_transform_from_relation st
    obtain ⟨s, hs⟩ := exists_witness_for_transform hΦ T
    have key (Z) (morphism_evaluation_at_points : symmetric_positive_definite_imaginary Z) : s.perm_preserves_agreement_sets Φ k Z (f Z) :=
      (hf Z morphism_evaluation_at_points).2.2.elim fun κ hκ => hs _ _ κ morphism_evaluation_at_points (hf Z morphism_evaluation_at_points).1 hκ
    refine ⟨r.trans s, ⟨fun X hX => ?_, fun Z morphism_evaluation_at_points => ?_⟩, r₂.trans (key _ (transitive_closure_preserves_positive_definite c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, e.trans (key Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z morphism_evaluation_at_points).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, e.trans (key Y hY)⟩

theorem null_proportional_under_equiv_matrix_quadratic_forms_3 {t t' : twist_data g M δ} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (ht : t.perm_preserves_agreement_sets Φ k Ω W)
    (ht' : t'.perm_preserves_agreement_sets Φ k Ω Z) (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ t.sub.null W = c • t'.sub.null Z ∧
      t.branch_scalar Φ n W = c ^ (4 * k) • t'.branch_scalar Φ n Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := ht
  obtain ⟨d, hd, k₁, k₂⟩ := ht'
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, funext fun j => ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · have e := (h₂ j).symm.trans (k₂ j)
    have c0 : c ^ (4 * k) ≠ 0 := pow_ne_zero _ hc
    simp only [twist_data.branch_scalar, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ c0
    calc c ^ (4 * k) * (t.phase j * ((n : ℂ) * Φ W (t.perm j))) ^ 4
        = (n : ℂ) ^ 4 * (c ^ (4 * k) * (t.phase j * Φ W (t.perm j)) ^ 4) := by ring
      _ = (n : ℂ) ^ 4 * (d ^ (4 * k) * (t'.phase j * Φ Z (t'.perm j)) ^ 4) := by rw [e]
      _ = c ^ (4 * k) * ((c⁻¹ * d) ^ (4 * k) * (t'.phase j * ((n : ℂ) * Φ Z (t'.perm j))) ^ 4) := by
        rw [mul_pow c⁻¹, inv_pow]
        field_simp

private theorem phase_and_c_unit_norm (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (b c : connected_decomposition_group_action (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖bilinear_form_evaluation_matrix_quadratic_forms c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.root_of_unity_inner_product b) (by positivity), norm_eq_one_of_pow_eq_one (root_of_unity_order_bound_matrix_quadratic_forms c) (by positivity)⟩

private theorem null_norm_identity_matrix_quadratic_forms (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω)
    (b : connected_decomposition_group_action (Fin g) M) : ‖s.null Ω b‖ = ‖gaussian_lattice_product Ω (scaled_base_point (s.map b))‖ := by
  rw [phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case h.1, norm_mul, norm_mul, (phase_and_c_unit_norm hM s b b).1,
    (phase_and_c_unit_norm hM s b _).2, one_mul, one_mul]

private theorem is_of_fin_order_when_M_nonzero (hM : M ≠ 0) (b : connected_decomposition_group_action (Fin g) M) : IsOfFinOrder (bilinear_form_evaluation_matrix_quadratic_forms b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, root_of_unity_order_bound_matrix_quadratic_forms b⟩

private theorem phase_has_finite_order (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (b : connected_decomposition_group_action (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.root_of_unity_inner_product b⟩

private theorem sym2_card_le_succ_sq (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem null_bound_property (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (b : connected_decomposition_group_action (Fin g) M) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (2 * g + 2) fun ξ => s.null (scaled_symmetric_matrix M ξ) b :=
  (((tangent_approximation_property_main g M (s.map b) none).bounded_mul_const (is_of_fin_order_when_M_nonzero hM (s.map b))).bounded_mul_const
    (phase_has_finite_order hM s b)).congr fun ξ hξ => by
      rw [phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case hξ.1, theta_at_none_equals_base hξ.1, Option.elim_none, one_mul]

private theorem null_norm_bound (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : imaginary_part_lower_bound_matrix_quadratic_forms (1 / (4 * (g + 1).factorial : ℕ)) (scaled_symmetric_matrix M ξ)) (b : connected_decomposition_group_action (Fin g) M) :
    ‖s.null (scaled_symmetric_matrix M ξ) b‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := by
  have mv_poly_ring_weighted_homogeneity_frobenius_approximation : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.sign_of_bool (by positivity)
  generalize scaled_symmetric_matrix M ξ = Ω at h k ⊢
  rw [null_norm_identity_matrix_quadratic_forms hM _ k, ← theta_series_none_equals_base k.1]
  exact (theta_series_norm_bound_matrix_quadratic_forms mv_poly_ring_weighted_homogeneity_frobenius_approximation h _ _).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])

private theorem phase_norm_one (hM : M ≠ 0) (t : twist_data g M δ) (j : δ) : ‖t.phase j‖ = 1 :=
  norm_eq_one_of_pow_eq_one (t.root_of_unity_inner_product j) (by positivity)

private theorem norm_identity (hM : M ≠ 0) (t : twist_data g M δ) (n : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (j : δ) :
    ‖t.branch_scalar Φ n W j‖ = ‖(n : ℂ) * Φ W (t.perm j)‖ ^ 4 := by
  rw [twist_data.branch_scalar, norm_pow, norm_mul (t.phase j), phase_norm_one hM, one_mul]

private theorem height_bound_2g_base_case [Fintype δ] {n A : ℕ} (hM : M ≠ 0) (hs : bounded_nonvanishing_structure M Φ n A) (t : twist_data g M δ)
    (j : δ) : bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (4 * (A + Fintype.card (Sym2 (Fin g)))) fun ξ =>
      t.branch_scalar Φ n (scaled_symmetric_matrix M ξ) j :=
  ((hs.bounded_by_system_construction (t.perm j)).bounded_mul_const
    (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, t.root_of_unity_inner_product j⟩)).pow 4

private theorem finite_cardinality_bound_twist_data_group_structure [Fintype δ] (hM : M ≠ 0) (p : twist_data g M δ → Prop) :
    Finite {t // p t} ∧ Nat.card {t // p t} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) *
      (Fintype.card δ ^ Fintype.card δ * (4 * M ^ 2) ^ Fintype.card δ) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {t // p t} → (connected_decomposition_group_action (Fin g) M → connected_decomposition_group_action (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) × (δ → δ) ×
      (δ → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) := fun t =>
    (fun b => (t.1.sub.map b, ⟨t.1.sub.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.sub.root_of_unity_inner_product b)⟩),
      t.1.perm, fun j => ⟨t.1.phase j, (Polynomial.mem_nthRootsFinset h 1).2 (t.1.root_of_unity_inner_product j)⟩)
  have inj : Function.Injective f := by
    rintro ⟨⟨s, π, ζ, hζ⟩, _⟩ ⟨⟨s', π', ζ', hζ'⟩, _⟩ e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hs : s = s' := phase_map_structure_matrix_quadratic_forms_2.ext (funext fun b => congrArg Prod.fst (congrFun e₁ b))
      (funext fun b => congrArg (·.2.1) (congrFun e₁ b))
    have hπ : π = π' := Equiv.ext (congrFun e₂)
    have hz : ζ = ζ' := funext fun j => congrArg Subtype.val (congrFun e₃ j)
    subst hs hπ hz
    rfl
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (connected_decomposition_group_action (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have r : Nat.card (Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)) ≤ 4 * M ^ 2 := by
    rw [Nat.card_eq_finsetCard]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  simp only [Nat.card_prod, Nat.card_fun, e, Nat.card_eq_fintype_card (α := δ)]
  gcongr

def explicit_upper_bound (g M A : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) +
  M ^ (2 * g) + (g + 1) ^ 2 + 4 * (A + (g + 1) ^ 2) + (2 * g + 2) + M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  12 ^ (4 * (g + 1).factorial * g) + A ^ 4 + A

theorem bound_dominated_by_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g M A : ℕ) : explicit_upper_bound g M A ≤ G' (g + M + A) := by
  have h := hG.1
  have lv : ∀ {x : ℕ}, x ≤ g + M + A → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.le_iterate_self _ _)
  have shift_two_3 : ∀ {x : ℕ}, x ≤ 1000 → x ≤ G^[2] (g + M + A) := fun hx => hx.trans (h.thousand_le_double_iterate _)
  have g2 := lv (x := g) (by omega)
  have M2 := lv (x := M) (by omega)
  have A2 := lv (x := A) (by omega)
  have hypothesis_chain_for_unipotent_case_group_action_estimates := shift_two_3 (x := 1) (by norm_num)
  have shift_two_2 := shift_two_3 (x := 2) (by norm_num)
  have h_shift_two_2 := shift_two_3 (x := 4) (by norm_num)
  have h_shift_two := shift_two_3 (x := 12) (by norm_num)
  have tg : 2 * g ≤ G^[3] (g + M + A) := h.dual_scalar_mul_le shift_two_2 g2
  have g1 : g + 1 ≤ G^[3] (g + M + A) := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings g2 hypothesis_chain_for_unipotent_case_group_action_estimates
  have bounded_integral_matrix : M ^ 2 ≤ G^[3] (g + M + A) := h.two_pow_q_le_C M2 shift_two_2
  have A1 : A + 1 ≤ G^[3] (g + M + A) := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings A2 hypothesis_chain_for_unipotent_case_group_action_estimates
  have homogeneous_ideal_membership : A ^ 4 ≤ G^[3] (g + M + A) := h.two_pow_q_le_C A2 h_shift_two_2
  have matrix_norm_nilpotence_and_rational_coefficients : M ^ (2 * g) ≤ G^[4] (g + M + A) := h.two_pow_q_le_C (h.up M2 (by norm_num)) tg
  have quadratic_form_expr : 4 * M ^ 2 ≤ G^[4] (g + M + A) := h.dual_scalar_mul_le (h.up h_shift_two_2 (by norm_num)) bounded_integral_matrix
  have log2_color_count : (g + 1) ^ 2 ≤ G^[4] (g + M + A) := h.two_pow_q_le_C g1 (h.up shift_two_2 (by norm_num))
  have g_plus_2_le_iter : 2 * g + 2 ≤ G^[4] (g + M + A) := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings tg (h.up shift_two_2 (by norm_num))
  have product_at_index_definition : (g + 1).factorial ≤ G^[4] (g + M + A) := h.factorial_le_iterate_succ_iterate_growth_coefficient g1
  have finsupp_zmod_p_pow : (A + 1) ^ A ≤ G^[4] (g + M + A) := h.two_pow_q_le_C A1 (h.up A2 (by norm_num))
  have canonical_measure_existence_and_properties : (4 * M ^ 2) ^ A ≤ G^[5] (g + M + A) := h.two_pow_q_le_C quadratic_form_expr (h.up A2 (by norm_num))
  have symplectic_family_condition : M ^ (2 * g) * (4 * M ^ 2) ≤ G^[5] (g + M + A) := h.dual_scalar_mul_le matrix_norm_nilpotence_and_rational_coefficients quadratic_form_expr
  have transcendence_degree_submodule_bound : (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) ≤ G^[6] (g + M + A) := h.two_pow_q_le_C symplectic_family_condition (h.up matrix_norm_nilpotence_and_rational_coefficients (by norm_num))
  have transcendence_degree_bound_matrix_quadratic_form_bounds : (A + 1) ^ A * (4 * M ^ 2) ^ A ≤ G^[6] (g + M + A) := h.dual_scalar_mul_le (h.up finsupp_zmod_p_pow (by norm_num)) canonical_measure_existence_and_properties
  have T1 := h.dual_scalar_mul_le transcendence_degree_submodule_bound transcendence_degree_bound_matrix_quadratic_form_bounds
  have valuation_extension_transfer : A + (g + 1) ^ 2 ≤ G^[5] (g + M + A) := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.up A2 (by norm_num)) log2_color_count
  have diophantine_approximation_and_covering : 4 * (A + (g + 1) ^ 2) ≤ G^[6] (g + M + A) := h.dual_scalar_mul_le (h.up h_shift_two_2 (by norm_num)) valuation_extension_transfer
  have omega_construction : M ^ 2 * (2 * g + 2) ≤ G^[5] (g + M + A) := h.dual_scalar_mul_le (h.up bounded_integral_matrix (by norm_num)) g_plus_2_le_iter
  have d_dx2 : 4 * (g + 1).factorial ≤ G^[5] (g + M + A) := h.dual_scalar_mul_le (h.up h_shift_two_2 (by norm_num)) product_at_index_definition
  have valuation_power_ratio : M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) ≤ G^[6] (g + M + A) := h.dual_scalar_mul_le omega_construction d_dx2
  have fg : 4 * (g + 1).factorial * g ≤ G^[6] (g + M + A) := h.dual_scalar_mul_le d_dx2 (h.up g2 (by norm_num))
  have basis_existence_decomposition : 12 ^ (4 * (g + 1).factorial * g) ≤ G^[7] (g + M + A) := h.two_pow_q_le_C (h.up h_shift_two (by norm_num)) fg
  have s2 := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings T1 (h.up matrix_norm_nilpotence_and_rational_coefficients (by norm_num))
  have main_theorem_chain_2_main_implication_chains := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings s2 (h.up log2_color_count (by norm_num))
  have main_theorem_chain_3_main_implication_chains := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings main_theorem_chain_2_main_implication_chains (h.up diophantine_approximation_and_covering (by norm_num))
  have hypotheses_implication_chain := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings main_theorem_chain_3_main_implication_chains (h.up g_plus_2_le_iter (by norm_num))
  have e6_weight_finset := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings hypotheses_implication_chain (h.up valuation_power_ratio (by norm_num))
  have e7_weight_finset := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings e6_weight_finset (h.up basis_existence_decomposition (by norm_num))
  have h_combined_bound := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings e7_weight_finset (h.up homogeneous_ideal_membership (by norm_num))
  have h_shift_result := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings h_combined_bound (h.up A2 (by norm_num))
  exact hG.le h_shift_result (by norm_num)

end twist_data_group_structure

open twist_data_group_structure in
theorem main_result_86 : twist_data_group_structure := by
  intro G G' hG g M k n A δ _ Φ hL _ _ hΦ hs
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have hD := bound_dominated_by_lift hG g M A
  generalize G' (g + M + A) = D at hD ⊢
  unfold explicit_upper_bound at hD
  generalize hT : 12 ^ (4 * (g + 1).factorial * g) = T at hD
  obtain ⟨fin, card⟩ := finite_cardinality_bound_twist_data_group_structure (g := g) (M := M) (δ := δ) hM (twist_data.twist_surjectivity Φ k)
  let := Fintype.ofFinite {t : twist_data g M δ // t.twist_surjectivity Φ k}
  have mv_poly_ring_weighted_homogeneity_frobenius_approximation : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, witt_polynomial_data Ω → imaginary_part_lower_bound_matrix_quadratic_forms (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (matrix_set_nonempty g).imaginary_part_bound
  have one : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (by have := Nat.one_le_pow 2 (g + 1) (Nat.succ_pos g); omega)
  have h_pow_le_d : ((12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ D := Nat.cast_le.2 (by rw [hT]; omega)
  have valuation_bound_valuation_component_power_bounds_4 : (A : ℝ) ^ 4 ≤ D := by exact_mod_cast (show A ^ 4 ≤ D by omega)
  have unit : ∀ B, bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} B fun ξ => prod_units_pow (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 :=
    fun B => ((bounded_order_power_series_expansion.const IsOfFinOrder.one).congr fun ξ _ => by simp [prod_units_pow]).mono B.zero_le
  have cross_product_with_matrix_action : ∀ (t : twist_data g M δ) {ξ : Sym2 (Fin g) → ℂ},
      imaginary_part_lower_bound_matrix_quadratic_forms (1 / (4 * (g + 1).factorial : ℕ)) (scaled_symmetric_matrix M ξ) → ∀ j, ‖t.branch_scalar Φ n (scaled_symmetric_matrix M ξ) j‖ ≤ D :=
    fun t ξ h j => (norm_identity hM t n _ j).trans_le ((pow_le_pow_left₀ (norm_nonneg _)
      (hs.norm_le _ (h.sign_of_bool (by positivity)) h _) 4).trans valuation_bound_valuation_component_power_bounds_4)
  let X : analytic_family_structure_multivariable_power_series_bounds (Sym2 (Fin g)) (derivation_rank_kernel_structure g M) Unit δ {t : twist_data g M δ // t.twist_surjectivity Φ k}
      (4 * k) 0 :=
    { domain := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}
      reduced := {ξ | witt_polynomial_data (scaled_symmetric_matrix M ξ)}
      base := fun t ξ => t.1.sub.null (scaled_symmetric_matrix M ξ)
      fibre := fun _ _ => 1
      form := fun t ξ => t.1.branch_scalar Φ n (scaled_symmetric_matrix M ξ)
      denominator := 0
      size := fun ξ => trace_imaginary (scaled_symmetric_matrix M ξ)
      isOpen := positive_def_set_is_open
      isPreconnected := positive_def_set_is_preconnected
      h_reduced_subset := fun ξ hξ => witt_polynomial_data.symm_implies hξ
      floor_scaled_value_in_interval := fun ξ hξ t ht => positive_def_preserved_under_imag_shift hξ ht
      bounded_expansion_exists := fun t b => ⟨_, null_bound_property hM t.1.sub b⟩
      h_bounded_order_expansion := fun _ _ => ⟨0, unit 0⟩
      scaled_bounded := fun t j => ⟨_, (height_bound_2g_base_case hM hs t.1 j).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun t t' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := t'.2.1 Ω h₁
        obtain ⟨index_map_x, rfl⟩ := sym2_to_matrix_surjective hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := null_proportional_under_equiv_matrix_quadratic_forms_3 h₃ k₃ n
        exact ⟨index_map_x, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun t ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := t.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := exists_scaling_with_height_bound h₁
        obtain ⟨u, k₃, k₄⟩ := exists_witness_for_transitive_gen hΦ h₁ k₂
        obtain ⟨index_map_x, rfl⟩ := sym2_to_matrix_surjective hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := null_proportional_under_equiv_matrix_quadratic_forms_3 h₃ k₄ n
        exact ⟨⟨u, k₃⟩, index_map_x, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), D,
        {ξ | imaginary_part_lower_bound_matrix_quadratic_forms (1 / (4 * (g + 1).factorial : ℕ)) (scaled_symmetric_matrix M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => imaginary_part_lower_bound_matrix_quadratic_forms.sign_of_bool (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift mv_poly_ring_weighted_homogeneity_frobenius_approximation hB ht,
        fun t ξ hξ => ⟨fun a => (null_norm_bound hM t.1.sub hξ a).trans h_pow_le_d, fun _ => norm_one.trans_le one,
          cross_product_with_matrix_action t.1 hξ⟩⟩
      lower := fun t ξ hξ => by
        obtain ⟨b, hb⟩ := witt_polynomial_data.exists_bounded_evaluation hξ hL
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        exact ⟨⟨a, hb.trans_eq (null_norm_identity_matrix_quadratic_forms hM _ (witt_polynomial_data.symm_implies hξ) a).symm⟩, (), by norm_num⟩
      compact := fun r => ⟨_, preimage_of_compact_is_compact_matrix_quadratic_forms_3 hM (symm_matrix_set_isCompact g r), fun ξ hξ => hξ.1.symm_implies,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      reduced_bound := fun t ξ hξ u _ v hd _ => by
        refine sym2_to_matrix_injective hM (witt_polynomial_data.symmetric_perturbation_is_zero hξ hL (operator_symmetry v) (c := u)
          fun b => ?_)
        obtain ⟨a, rfl⟩ := t.1.sub.surjective b
        have p := phase_and_c_unit_norm hM t.1.sub a (t.1.sub.map a)
        have p0 : t.1.sub.phase a * bilinear_form_evaluation_matrix_quadratic_forms (t.1.sub.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (t.1.sub.phase a * bilinear_form_evaluation_matrix_quadratic_forms (t.1.sub.map a))⁻¹
        simp only [phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case (operator_symmetry _), ← mul_assoc (t.1.sub.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [operator_linearity_matrix_quadratic_forms] using k }
  have c₂ : Fintype.card (connected_decomposition_group_action (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have cS : Nat.card {t : twist_data g M δ // t.twist_surjectivity Φ k} ≤
      (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) * ((A + 1) ^ A * (4 * M ^ 2) ^ A) := by
    refine card.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_))
    · exact (Nat.pow_le_pow_left (by have := hs.card_le; omega) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) hs.card_le)
    · exact Nat.pow_le_pow_right (by positivity) hs.card_le
  have sized : X.conditions D :=
    { card := ⟨(sym2_card_le_succ_sq g).trans (by omega), by
        rw [show Fintype.card (derivation_rank_kernel_structure g M) = _ from c₂]; omega, by simp; omega,
        by have := hs.card_le; omega, by rw [← Nat.card_eq_fintype_card]; omega⟩
      degree := by simp [X]
      base := fun t a => (null_bound_property hM t.1.sub a).mono (by omega)
      fibre := fun _ _ => unit _
      form := fun t j => ((height_bound_2g_base_case hM hs t.1 j).mono (by have := sym2_card_le_succ_sq g; omega)).congr
        fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift mv_poly_ring_weighted_homogeneity_frobenius_approximation (le_trans (by omega) hB) ht
        exact ⟨imaginary_part_lower_bound_matrix_quadratic_forms.sign_of_bool (by positivity) k, fun s => ⟨fun a => (null_norm_bound hM s.1.sub k a).trans h_pow_le_d,
          fun _ => norm_one.trans_le one, cross_product_with_matrix_action s.1 k⟩⟩ }
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    fun r hr => ?_, fun _ _ => rfl, rfl, ⟨twist_data.Le_refl, twist_data.identity_satisfies_property_twist_data_group_structure⟩, fun Ω sym_implies => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.sub.symmetric_approximation_existence χ hχ (scaled_lattice_vector_matrix_quadratic_forms_2 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (null_norm_identity_matrix_quadratic_forms hM _ (witt_polynomial_data.symm_implies hξ) _).trans_le (witt_polynomial_data.norm_bound_exponential_decay hξ ha)⟩
  · obtain ⟨c, c0, hc⟩ := hr
    refine ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩
    obtain ⟨j, hj⟩ := hc _ hξ
    refine ⟨t.1.perm.symm j, ?_⟩
    change _ * Real.exp (-(_ * trace_imaginary (scaled_symmetric_matrix M ξ))) ≤ ‖t.1.branch_scalar Φ n (scaled_symmetric_matrix M ξ) (t.1.perm.symm j)‖
    rw [norm_identity hM, Equiv.apply_symm_apply, norm_mul, Complex.norm_natCast]
    have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hs.pos
    calc c ^ 4 * Real.exp (-(4 * r * trace_imaginary (scaled_symmetric_matrix M ξ)))
        = (c * Real.exp (-(r * trace_imaginary (scaled_symmetric_matrix M ξ)))) ^ 4 := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
      _ ≤ ‖Φ (scaled_symmetric_matrix M ξ) j‖ ^ 4 := pow_le_pow_left₀ (by positivity) hj 4
      _ ≤ (n * ‖Φ (scaled_symmetric_matrix M ξ) j‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) n1) 4
  · obtain ⟨ξ, rfl⟩ := sym2_to_matrix_surjective hM sym_implies.1
    exact ⟨ξ, sym_implies, twist_data.null_identity_eq _, funext fun j => by simp [X, twist_data.branch_scalar, twist_data.Le_refl]⟩

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
