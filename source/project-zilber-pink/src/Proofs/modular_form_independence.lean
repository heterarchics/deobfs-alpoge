module

public import Proofs.sieve_parameter_bounds_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

section Defs
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (saturation_set → ZMod q) → W.M.F)

def psi_alpha (X : saturation_set → ZMod q) (E : saturation_set → ZMod P) : W.M.F := ρ • yo (coprimality_of_Z_up X fun ω => -inv_apply_2 E ω) ⊞₂ l • gamma_condition W X
open Classical in
def conditional_modular_form_map (E : saturation_set → ZMod P) : W.M.F :=
  if h : ∃ X : saturation_set → ZMod q, proper_analytic_action_data (pair_height_add X E) then preserves_truncation E (psi_alpha l ρ yo h.choose E) else 0

private theorem indep_preserved_under_composition {Δ : Type} {X : saturation_set → ZMod q} {A : saturation_set → Δ} (hX : proper_analytic_action_data X) (hi : Indep X A)
    (f : Δ → ℤ) : proper_analytic_action_data (coprimality_of_Z_up X fun ω => f (A ω)) ∧ Indep (coprimality_of_Z_up X fun ω => f (A ω)) A :=
  hi.apply_equiv_x hX fun c => Equiv.addRight (f c : ZMod q)

private theorem negation_pair_relation {m : ℕ} (E : saturation_set → ZMod m) : measurable_wrt (fun ω => -inv_apply_2 E ω) E :=
  fun ω ω' e => by simp only [inv_apply_2]; rw [e]

omit [NeZero q] in
private theorem shifted_sequence_satisfies_property {Δ : Type} {X : saturation_set → ZMod q} {Z : saturation_set → Δ} {V : saturation_set → ℤ} (hV : measurable_wrt V Z) :
    measurable_wrt (coprimality_of_Z_up X V) (pair_height_add X Z) := fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [coprimality_of_Z_up, h₁, hV ω ω' h₂]

private theorem mutual_relation_under_perturbation {Δ Θ : Type} [AddCommGroup Θ] (Z : saturation_set → Δ) (G : saturation_set → Θ) (c : Δ → Θ) :
    measurable_wrt (pair_height_add Z fun ω => G ω + c (Z ω)) (pair_height_add Z G) ∧
      measurable_wrt (pair_height_add Z G) (pair_height_add Z fun ω => G ω + c (Z ω)) := by
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  · simp only [pair_height_add, h₁, h₂]
  · simp only [h₁, add_left_inj] at h₂
    simp only [pair_height_add, h₁, h₂]

private theorem independence_of_combined_map {X : saturation_set → ZMod q} {E E' S : saturation_set → ZMod P} (hX : proper_analytic_action_data X)
    (hi : Indep X (pair_height_add E E'))
    (hS : proper_analytic_action_data S ∧ Indep S E') (hf : measurable_wrt S (pair_height_add E E')) : proper_analytic_action_data (pair_height_add X S) ∧ Indep E' (pair_height_add X S) :=
  ⟨indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hS.1, hi.mono (Z_independent_of_itself X) hf⟩,
    (Indep.shift_associativity (hi.mono (Z_independent_of_itself X) (indep_pair_transitivity (Z_satisfies_property_with_shift E E') hf)) hS.2.symm).2⟩

variable {yo} (hy : Eqv yo) {X : saturation_set → ZMod q} {E : saturation_set → ZMod P}
theorem distribution_of_negated_shift (hu : proper_analytic_action_data (pair_height_add X E)) : proper_analytic_action_data (coprimality_of_Z_up X fun ω => -inv_apply_2 E ω) :=
  (indep_preserved_under_composition (independent_family_measure.joint_valid_implies_component_valid hu) (indep_pair_iff_probabilistic_independence_bounds_3.1 hu).2.2 fun c => -(c.val : ℤ)).1

include hy
private theorem orthogonality_of_shifted_terms (hu : proper_analytic_action_data (pair_height_add X E)) :
    stabilizer_of_coloring (pair_height_add X E) (ρ • yo (coprimality_of_Z_up X fun ω => -inv_apply_2 E ω)) ∧ stabilizer_of_coloring (pair_height_add X E) (l • gamma_condition W X) :=
  ⟨equivariant_smul_measurable hy (distribution_of_negated_shift hu) (shifted_sequence_satisfies_property (negation_pair_relation E)) ρ,
    measurable_smul_closed ((W_Z_satisfies_predicate (independent_family_measure.joint_valid_implies_component_valid hu).1).mono (array_satisfies_property_with_shift X E)) l⟩

theorem equivariance_of_construction_sieve_projection_bounds (hu : proper_analytic_action_data (pair_height_add X E)) (g : equiv_relabeling_as_monodromy_matrix) :
    g • psi_alpha l ρ yo X E = psi_alpha l ρ yo (loc_action g X) (loc_action g E) := by
  rw [psi_alpha, psi_alpha, smul_add_distributive, smul_comm g ρ, hy g _ (distribution_of_negated_shift hu), smul_comm g l,
    W_equivariance g (independent_family_measure.joint_valid_implies_component_valid hu).1]
  rfl

theorem orthogonality_of_full_construction (hu : proper_analytic_action_data (pair_height_add X E)) : stabilizer_of_coloring (pair_height_add X E) (psi_alpha l ρ yo X E) :=
  predicate_closed_under_addition_sieve_projection_bounds (orthogonality_of_shifted_terms l ρ hy hu).1 (orthogonality_of_shifted_terms l ρ hy hu).2

theorem shift_equiv_modulus (hu : proper_analytic_action_data (pair_height_add X E)) : conditional_modular_form_map l ρ yo E = preserves_truncation E (psi_alpha l ρ yo X E) := by
  have ex : ∃ X' : saturation_set → ZMod q, proper_analytic_action_data (pair_height_add X' E) := ⟨X, hu⟩
  rw [conditional_modular_form_map, dite_eq_left ex]
  obtain ⟨g, hg⟩ := conj' hu.1 ex.choose_spec.1 fun c => (hu.2 c).trans (ex.choose_spec.2 c).symm
  have hE : loc_action g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  calc preserves_truncation E (psi_alpha l ρ yo ex.choose E) = preserves_truncation E (g • psi_alpha l ρ yo X E) := by
        rw [equivariance_of_construction_sieve_projection_bounds l ρ hy hu g, hE,
          show loc_action g X = ex.choose from funext fun ω => congrArg Prod.fst (congrFun hg ω)]
    _ = g • preserves_truncation E (psi_alpha l ρ yo X E) := by rw [barycenter_equivariance_probabilistic_independence_bounds_3, hE]
    _ = preserves_truncation E (psi_alpha l ρ yo X E) := holds_for_shifted E _ g hE

theorem shift_is_equidecomposition : Eqv (conditional_modular_form_map l ρ yo : (saturation_set → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := integer_module_rank_bound (ZMod q) hE.1
  have hu : proper_analytic_action_data (pair_height_add X E) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hE, hi⟩
  rw [shift_equiv_modulus l ρ hy hu, barycenter_equivariance_probabilistic_independence_bounds_3, equivariance_of_construction_sieve_projection_bounds l ρ hy hu g]
  exact (shift_equiv_modulus l ρ hy (X := loc_action g X) (E := loc_action g E) (hu.loc_action g)).symm

theorem shift_convolution_identity [W.IsDense] {Γ : Type} {Z : saturation_set → Γ} (hu : proper_analytic_action_data (pair_height_add X E))
    (hi : Indep Z (pair_height_add X E)) {a : W.M.F}
    (hN : is_nonpositive_on_special_set a) (ha : stabilizer_of_coloring Z a) : a ⊞₂ conditional_modular_form_map l ρ yo E = preserves_truncation (pair_height_add Z E) (a ⊞₂ psi_alpha l ρ yo X E) := by
  rw [shift_equiv_modulus l ρ hy hu, projection_commutes_with_addition hi (Z_satisfies_property_with_shift X E) hN ha (orthogonality_of_full_construction l ρ hy hu)]

end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : flat_sequence W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (saturation_set → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : two_condition_approximation_structure T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)

omit [Fact p.Prime] in
private theorem lift_in_range (E : saturation_set → ZMod (p ^ n)) (ω : saturation_set) :
    (0 : ℝ) ≤ inv_apply_2 E ω ∧ (inv_apply_2 E ω : ℝ) < (p : ℝ) ^ n := by
  have := ZMod.val_lt (E ω)
  simp only [inv_apply_2, Int.cast_natCast]
  exact ⟨by positivity, by exact_mod_cast this⟩

omit [NeZero p] in
private theorem two_pow_q_leq_C : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

omit [Fact p.Prime] [NeZero p] in
private theorem interpolation_is_nonvanishing (E E' : saturation_set → ZMod (p ^ n)) (s : ℤ) : measurable_wrt (height_inv_real_le_two E E' s) (pair_height_add E E') :=
    fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [height_inv_real_le_two, h₁, h₂]

omit [Fact p.Prime] in
private theorem interpolation_preserves_independence (s : ℤ) {E E' : saturation_set → ZMod (p ^ n)} (hu : proper_analytic_action_data (pair_height_add E E')) {X : saturation_set → ZMod q}
    (hX : proper_analytic_action_data X) (hi : Indep X (pair_height_add E E')) :
    proper_analytic_action_data (pair_height_add X (height_inv_real_le_two E E' s)) ∧ Indep E' (pair_height_add X (height_inv_real_le_two E E' s)) :=
  independence_of_combined_map (S := height_inv_real_le_two E E' s) hX hi ((indep_pair_iff_probabilistic_independence_bounds_3.1 hu).2.2.apply_equiv_x (independent_family_measure.joint_valid_implies_component_valid hu)
    fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c)) (interpolation_is_nonvanishing E E' s)

include hy in
private theorem interpolation_distance_bound_sieve_projection_bounds (s : ℤ) {E E' : saturation_set → ZMod (p ^ n)} {X X' : saturation_set → ZMod q}
    (h₁ : proper_analytic_action_data (pair_height_add X (height_inv_real_le_two E E' s)) ∧ Indep E' (pair_height_add X (height_inv_real_le_two E E' s)))
    (h₂ : proper_analytic_action_data (pair_height_add X' E) ∧ Indep E' (pair_height_add X' E)) {a : W.M.F} (hN : is_nonpositive_on_special_set a) (ha : stabilizer_of_coloring E' a) :
    dist (a ⊞₂ conditional_modular_form_map l ρ yo (height_inv_real_le_two E E' s)) (a ⊞₂ conditional_modular_form_map l ρ yo E) ≤
      dist (a ⊞₂ psi_alpha l ρ yo X (height_inv_real_le_two E E' s)) (a ⊞₂ psi_alpha l ρ yo X' E) := by
  have h := mutual_relation_under_perturbation E' E fun e => (s : ZMod (p ^ n)) * e
  rw [shift_convolution_identity l ρ hy h₁.1 h₁.2 hN ha, shift_convolution_identity l ρ hy h₂.1 h₂.2 hN ha,
    barycenter_eq_of_equivalent (Z := pair_height_add E' (height_inv_real_le_two E E' s)) h.1 h.2]
  exact conditional_expectation_is_contraction _ _ _

include hj hP hm

omit [W.IsDense] in
theorem approximation_error_bound_sieve_projection_bounds {Δ : Type} {X : saturation_set → ZMod q} {A : saturation_set → Δ} {V : saturation_set → ℤ} {E : saturation_set → ZMod (p ^ n)}
    (hX : proper_analytic_action_data X) (hi : Indep X A) (hV : measurable_wrt V A) (hE : measurable_wrt E A)
    (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (coprimality_of_Z_up X fun ω => V ω - inv_apply_2 E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (hi.mono (Z_independent_of_itself X) fun ω ω' e => ?_) fun ω => ⟨?_, ?_⟩
  · show V ω - inv_apply_2 E ω = V ω' - inv_apply_2 E ω'
    rw [hV ω ω' e, inv_apply_2, inv_apply_2, hE ω ω' e]
  · have h : ((p ^ n : ℕ) : ℤ) ∣ V ω - inv_apply_2 E ω := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res ω, inv_apply_2, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    exact (pow_dvd_pow (p : ℤ) hj).trans (by exact_mod_cast h)
  · have := lift_in_range E ω
    have := size ω
    have := two_pow_q_leq_C (p := p) (n := n)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith

omit [W.IsDense] in
private theorem linear_combination_error_bound {s : ℕ} (hs : s ≤ p) {E E' : saturation_set → ZMod (p ^ n)} {Y : saturation_set → ZMod q}
    (hY : proper_analytic_action_data Y) (hi : Indep Y (pair_height_add E E')) :
    dist (yo (coprimality_of_Z_up Y fun ω => (inv_apply_2 E ω + s * inv_apply_2 E' ω) - inv_apply_2 (height_inv_real_le_two E E' s) ω)) (yo Y) ≤ δ := by
  refine approximation_error_bound_sieve_projection_bounds hj hP hm hY hi (fun ω ω' e => ?_) (interpolation_is_nonvanishing E E' s) (fun ω => by simp [inv_apply_2, height_inv_real_le_two])
    fun ω => ?_
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    simp only [inv_apply_2, h₁, h₂]
  · have := lift_in_range E ω
    have h' := lift_in_range E' ω
    have : (s : ℝ) * inv_apply_2 E' ω ≤ (p : ℝ) ^ (n + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast hs) h'.2.le h'.1 (Nat.cast_nonneg p)
    have := two_pow_q_leq_C (p := p) (n := n)
    have := (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    push_cast
    constructor <;> nlinarith

include hy
theorem shift_satisfies_delta_condition : approx_pair_shift_probabilistic_independence_bounds_2 (ρ * δ) (conditional_modular_form_map l ρ yo : (saturation_set → ZMod (p ^ n)) → W.M.F) fun E => l • gamma_condition W E := by
  intro E E' hu
  obtain ⟨X, hX, h_not_in_ideal_4⟩ := integer_module_rank_bound (ZMod q) hu.1
  obtain ⟨-, h_k_exists_3, h_idempotent⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have h₂ : proper_analytic_action_data (coprimality_of_Z_up X fun ω => -inv_apply_2 E' ω) ∧ Indep (coprimality_of_Z_up X fun ω => -inv_apply_2 E' ω) (pair_height_add E E') :=
    indep_preserved_under_composition hX h_not_in_ideal_4 fun c => -(c.2.val : ℤ)
  have hY : proper_analytic_action_data (coprimality_of_Z_up (coprimality_of_Z_up X fun ω => -inv_apply_2 E' ω) fun ω => -inv_apply_2 E ω) ∧
      Indep (coprimality_of_Z_up (coprimality_of_Z_up X fun ω => -inv_apply_2 E' ω) fun ω => -inv_apply_2 E ω) (pair_height_add E E') :=
    indep_preserved_under_composition h₂.1 h₂.2 fun c => -(c.1.val : ℤ)
  have p₁ := interpolation_preserves_independence 1 hu hX h_not_in_ideal_4
  have p₂ := independence_of_combined_map h₂.1 h₂.2 ⟨independent_family_measure.joint_valid_implies_component_valid hu, h_idempotent⟩ (array_satisfies_property_with_shift E E')
  have le_add_dup : is_nonpositive_on_special_set (l • gamma_condition W E') := (loc_implies_of_construction h_k_exists_3.1).smul l
  have fa : stabilizer_of_coloring E' (l • gamma_condition W E') := measurable_smul_closed (W_Z_satisfies_predicate h_k_exists_3.1) l
  have h := mutual_relation_under_perturbation E' X fun e : ZMod (p ^ n) => ((-(e.val : ℤ) : ℤ) : ZMod q)
  rw [show (fun ω => E ω + E' ω) = height_inv_real_le_two E E' 1 from funext fun ω => by simp [height_inv_real_le_two],
    op_commutativity _ (l • gamma_condition W E'), op_commutativity _ (l • gamma_condition W E')]
  refine (interpolation_distance_bound_sieve_projection_bounds hy l ρ 1 p₁ p₂ le_add_dup fa).trans ?_
  have f₁ := orthogonality_of_shifted_terms l ρ hy p₁.1
  have f₂ := orthogonality_of_shifted_terms l ρ hy p₂.1
  rw [psi_alpha, psi_alpha, independent_free_convolution_associativity p₁.2 le_add_dup fa f₁.1 f₁.2, independent_free_convolution_associativity p₂.2 le_add_dup fa f₂.1 f₂.2, ← box_equivariant, ← box_equivariant,
    ← (indep_pair_map_add_and_orthogonal (p₁.2.mono (Z_independent_of_itself E') (array_satisfies_property_with_shift _ _))).1,
    ← (indep_pair_map_add_and_orthogonal (p₂.2.mono (Z_independent_of_itself E') (array_satisfies_property_with_shift _ _))).1, W_eq_of_mutual_equiv h.2 h.1]
  refine (add_left_lipschitz _ _ _).trans ?_
  rw [normed_smul_metric_space.dist_smul_nnreal]
  refine mul_le_mul_of_nonneg_left ?_ ρ.2
  convert linear_combination_error_bound hj hP hm (Fact.out : p.Prime).one_lt.le hY.1 hY.2 using 3
  funext ω
  simp only [coprimality_of_Z_up]
  push_cast
  ring

theorem shift_by_p_distance_bound {E E' : saturation_set → ZMod (p ^ n)} (hu : proper_analytic_action_data (pair_height_add E E')) :
    dist (ρ • epsilon_bound_v2 η lam • T.G j E' ⊞₂ conditional_modular_form_map l ρ yo (height_inv_real_le_two E E' p))
      (ρ • epsilon_bound_v2 η lam • T.G j E' ⊞₂ conditional_modular_form_map l ρ yo E) ≤ 2 * (ρ * δ) := by
  obtain ⟨X, hX, h_not_in_ideal_4⟩ := integer_module_rank_bound (ZMod q) hu.1
  obtain ⟨-, h_k_exists_3, h_idempotent⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have h₁ := indep_preserved_under_composition hX h_not_in_ideal_4 fun c => -(c.1.val : ℤ)
  have hY : proper_analytic_action_data (coprimality_of_Z_up (coprimality_of_Z_up X fun ω => -inv_apply_2 E ω) fun ω => -(p * inv_apply_2 E' ω)) ∧
      Indep (coprimality_of_Z_up (coprimality_of_Z_up X fun ω => -inv_apply_2 E ω) fun ω => -(p * inv_apply_2 E' ω)) (pair_height_add E E') :=
    indep_preserved_under_composition h₁.1 h₁.2 fun c => -(p * (c.2.val : ℤ))
  have p₁ := interpolation_preserves_independence p hu hX h_not_in_ideal_4
  have p₂ := independence_of_combined_map hX h_not_in_ideal_4 ⟨independent_family_measure.joint_valid_implies_component_valid hu, h_idempotent⟩ (array_satisfies_property_with_shift E E')
  have Z_is_equivalence := T.G_satisfies_property j hj.le
  have le_add_dup : is_nonpositive_on_special_set (ρ • epsilon_bound_v2 η lam • T.G j E') := ((Z_is_equivalence.valid_implies_well_formed E' h_k_exists_3).smul _).smul ρ
  have fa : stabilizer_of_coloring E' (ρ • epsilon_bound_v2 η lam • T.G j E') := measurable_smul_closed (measurable_smul_closed (Z_is_equivalence.eqv.span_implies h_k_exists_3) _) ρ
  refine (interpolation_distance_bound_sieve_projection_bounds hy l ρ p p₁ p₂ le_add_dup fa).trans ?_
  have f₁ := orthogonality_of_shifted_terms l ρ hy p₁.1
  have f₂ := orthogonality_of_shifted_terms l ρ hy p₂.1
  rw [psi_alpha, psi_alpha, (dist_add_indep_eq p₁.2 le_add_dup fa f₁.1 f₁.2).2, (dist_add_indep_eq p₂.2 le_add_dup fa f₂.1 f₂.2).2,
    ← box_equivariant, ← box_equivariant,
    op_commutativity (epsilon_bound_v2 η lam • T.G j E'), op_commutativity (epsilon_bound_v2 η lam • T.G j E')]
  refine (add_left_lipschitz _ _ _).trans ?_
  rw [normed_smul_metric_space.dist_smul_nnreal, show 2 * ((ρ : ℝ) * δ) = ρ * (δ + δ) by ring]
  refine mul_le_mul_of_nonneg_left ((dist_triangle _ (yo (coprimality_of_Z_up (coprimality_of_Z_up X fun ω => -inv_apply_2 E ω)
    fun ω => -(p * inv_apply_2 E' ω)) ⊞₂ epsilon_bound_v2 η lam • T.G j E') _).trans
    (add_le_add ((add_left_lipschitz _ _ _).trans ?_)
      (hP.two _ E' (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h₁.1, h_k_exists_3, h₁.2.mono (Z_independent_of_itself _) (Z_satisfies_property_with_shift E E')⟩)))) ρ.2
  convert linear_combination_error_bound hj hP hm le_rfl hY.1 hY.2 using 3
  funext ω
  simp only [coprimality_of_Z_up]
  push_cast
  ring

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
