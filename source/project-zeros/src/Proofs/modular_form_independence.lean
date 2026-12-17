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
  (yo : (product_finite_type → ZMod q) → W.M.F)

def psi_alpha (X : product_finite_type → ZMod q) (E : product_finite_type → ZMod P) : W.M.F := ρ • yo (shift_label X fun ω => -lift_vec_to_O E ω) ⊞₂ l • kernel_quotient_path_construction W X
open Classical in
def construct_height_function (E : product_finite_type → ZMod P) : W.M.F :=
  if h : ∃ X : product_finite_type → ZMod q, uniform_random_variable (shifted_pair X E) then preserves_truncation E (psi_alpha l ρ yo h.choose E) else 0

private theorem indep_preserved_under_composition {Δ : Type} {X : product_finite_type → ZMod q} {A : product_finite_type → Δ} (hX : uniform_random_variable X) (hi : Indep X A)
    (f : Δ → ℤ) : uniform_random_variable (shift_label X fun ω => f (A ω)) ∧ Indep (shift_label X fun ω => f (A ω)) A :=
  hi.rel_update hX fun c => Equiv.addRight (f c : ZMod q)

private theorem negation_pair_relation {m : ℕ} (E : product_finite_type → ZMod m) : measurable_wrt (fun ω => -lift_vec_to_O E ω) E :=
  fun ω ω' e => by simp only [lift_vec_to_O]; rw [e]

omit [NeZero q] in
private theorem shifted_sequence_satisfies_property {Δ : Type} {X : product_finite_type → ZMod q} {Z : product_finite_type → Δ} {V : product_finite_type → ℤ} (hV : measurable_wrt V Z) :
    measurable_wrt (shift_label X V) (shifted_pair X Z) := fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [shift_label, h₁, hV ω ω' h₂]

private theorem mutual_relation_under_perturbation {Δ Θ : Type} [AddCommGroup Θ] (Z : product_finite_type → Δ) (G : product_finite_type → Θ) (c : Δ → Θ) :
    measurable_wrt (shifted_pair Z fun ω => G ω + c (Z ω)) (shifted_pair Z G) ∧
      measurable_wrt (shifted_pair Z G) (shifted_pair Z fun ω => G ω + c (Z ω)) := by
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  · simp only [shifted_pair, h₁, h₂]
  · simp only [h₁, add_left_inj] at h₂
    simp only [shifted_pair, h₁, h₂]

private theorem independence_of_combined_map {X : product_finite_type → ZMod q} {E E' S : product_finite_type → ZMod P} (hX : uniform_random_variable X)
    (hi : Indep X (shifted_pair E E'))
    (hS : uniform_random_variable S ∧ Indep S E') (hf : measurable_wrt S (shifted_pair E E')) : uniform_random_variable (shifted_pair X S) ∧ Indep E' (shifted_pair X S) :=
  ⟨indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hS.1, hi.mono (indep_self X) hf⟩,
    (Indep.associativity_x (hi.mono (indep_self X) (weak_dependence_of_pair (indep_right E E') hf)) hS.2.symm).2⟩

variable {yo} (hy : Eqv yo) {X : product_finite_type → ZMod q} {E : product_finite_type → ZMod P}
theorem distribution_of_negated_shift (hu : uniform_random_variable (shifted_pair X E)) : uniform_random_variable (shift_label X fun ω => -lift_vec_to_O E ω) :=
  (indep_preserved_under_composition (independent_family_measure.indep_fst hu) (indep_pair_iff_probabilistic_independence_bounds_3.1 hu).2.2 fun c => -(c.val : ℤ)).1

include hy
private theorem orthogonality_of_shifted_terms (hu : uniform_random_variable (shifted_pair X E)) :
    stabilizer_of_coloring (shifted_pair X E) (ρ • yo (shift_label X fun ω => -lift_vec_to_O E ω)) ∧ stabilizer_of_coloring (shifted_pair X E) (l • kernel_quotient_path_construction W X) :=
  ⟨equivariant_smul_measurable hy (distribution_of_negated_shift hu) (shifted_sequence_satisfies_property (negation_pair_relation E)) ρ,
    scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate (independent_family_measure.indep_fst hu).1).mono (indep_left X E)) l⟩

theorem equivariance_of_construction_sieve_projection_bounds (hu : uniform_random_variable (shifted_pair X E)) (g : equiv_relabeling_as_monodromy_matrix) :
    g • psi_alpha l ρ yo X E = psi_alpha l ρ yo (loc_action g X) (loc_action g E) := by
  rw [psi_alpha, psi_alpha, smul_add_distributive, smul_comm g ρ, hy g _ (distribution_of_negated_shift hu), smul_comm g l,
    W_equivariance g (independent_family_measure.indep_fst hu).1]
  rfl

theorem orthogonality_of_full_construction (hu : uniform_random_variable (shifted_pair X E)) : stabilizer_of_coloring (shifted_pair X E) (psi_alpha l ρ yo X E) :=
  indep_add_mem (orthogonality_of_shifted_terms l ρ hy hu).1 (orthogonality_of_shifted_terms l ρ hy hu).2

theorem shift_equiv_modulus (hu : uniform_random_variable (shifted_pair X E)) : construct_height_function l ρ yo E = preserves_truncation E (psi_alpha l ρ yo X E) := by
  have ex : ∃ X' : product_finite_type → ZMod q, uniform_random_variable (shifted_pair X' E) := ⟨X, hu⟩
  rw [construct_height_function, dite_eq_left ex]
  obtain ⟨g, hg⟩ := conj' hu.1 ex.choose_spec.1 fun c => (hu.2 c).trans (ex.choose_spec.2 c).symm
  have hE : loc_action g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  calc preserves_truncation E (psi_alpha l ρ yo ex.choose E) = preserves_truncation E (g • psi_alpha l ρ yo X E) := by
        rw [equivariance_of_construction_sieve_projection_bounds l ρ hy hu g, hE,
          show loc_action g X = ex.choose from funext fun ω => congrArg Prod.fst (congrFun hg ω)]
    _ = g • preserves_truncation E (psi_alpha l ρ yo X E) := by rw [barycenter_equivariance_probabilistic_independence_bounds_3, hE]
    _ = preserves_truncation E (psi_alpha l ρ yo X E) := holds_for_shifted E _ g hE

theorem shift_is_equidecomposition : Eqv (construct_height_function l ρ yo : (product_finite_type → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := exists_independent_rename (ZMod q) hE.1
  have hu : uniform_random_variable (shifted_pair X E) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hE, hi⟩
  rw [shift_equiv_modulus l ρ hy hu, barycenter_equivariance_probabilistic_independence_bounds_3, equivariance_of_construction_sieve_projection_bounds l ρ hy hu g]
  exact (shift_equiv_modulus l ρ hy (X := loc_action g X) (E := loc_action g E) (hu.loc_action g)).symm

theorem shift_convolution_identity [W.IsDense] {Γ : Type} {Z : product_finite_type → Γ} (hu : uniform_random_variable (shifted_pair X E))
    (hi : Indep Z (shifted_pair X E)) {a : W.M.F}
    (hN : is_nonpositive_on_special_set a) (ha : stabilizer_of_coloring Z a) : a ⊞₂ construct_height_function l ρ yo E = preserves_truncation (shifted_pair Z E) (a ⊞₂ psi_alpha l ρ yo X E) := by
  rw [shift_equiv_modulus l ρ hy hu, projection_commutes_with_addition hi (indep_right X E) hN ha (orthogonality_of_full_construction l ρ hy hu)]

end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : flat_sequence W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (product_finite_type → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : two_condition_approximation_structure T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)

omit [Fact p.Prime] in
private theorem lift_in_range (E : product_finite_type → ZMod (p ^ n)) (ω : product_finite_type) :
    (0 : ℝ) ≤ lift_vec_to_O E ω ∧ (lift_vec_to_O E ω : ℝ) < (p : ℝ) ^ n := by
  have := ZMod.val_lt (E ω)
  simp only [lift_vec_to_O, Int.cast_natCast]
  exact ⟨by positivity, by exact_mod_cast this⟩

omit [NeZero p] in
private theorem two_pow_q_leq_C : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

omit [Fact p.Prime] [NeZero p] in
private theorem interpolation_is_nonvanishing (E E' : product_finite_type → ZMod (p ^ n)) (s : ℤ) : measurable_wrt (span_scaled_element E E' s) (shifted_pair E E') :=
    fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [span_scaled_element, h₁, h₂]

omit [Fact p.Prime] in
private theorem interpolation_preserves_independence (s : ℤ) {E E' : product_finite_type → ZMod (p ^ n)} (hu : uniform_random_variable (shifted_pair E E')) {X : product_finite_type → ZMod q}
    (hX : uniform_random_variable X) (hi : Indep X (shifted_pair E E')) :
    uniform_random_variable (shifted_pair X (span_scaled_element E E' s)) ∧ Indep E' (shifted_pair X (span_scaled_element E E' s)) :=
  independence_of_combined_map (S := span_scaled_element E E' s) hX hi ((indep_pair_iff_probabilistic_independence_bounds_3.1 hu).2.2.rel_update (independent_family_measure.indep_fst hu)
    fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c)) (interpolation_is_nonvanishing E E' s)

include hy in
private theorem interpolation_distance_bound_sieve_projection_bounds (s : ℤ) {E E' : product_finite_type → ZMod (p ^ n)} {X X' : product_finite_type → ZMod q}
    (h₁ : uniform_random_variable (shifted_pair X (span_scaled_element E E' s)) ∧ Indep E' (shifted_pair X (span_scaled_element E E' s)))
    (h₂ : uniform_random_variable (shifted_pair X' E) ∧ Indep E' (shifted_pair X' E)) {a : W.M.F} (hN : is_nonpositive_on_special_set a) (ha : stabilizer_of_coloring E' a) :
    dist (a ⊞₂ construct_height_function l ρ yo (span_scaled_element E E' s)) (a ⊞₂ construct_height_function l ρ yo E) ≤
      dist (a ⊞₂ psi_alpha l ρ yo X (span_scaled_element E E' s)) (a ⊞₂ psi_alpha l ρ yo X' E) := by
  have h := mutual_relation_under_perturbation E' E fun e => (s : ZMod (p ^ n)) * e
  rw [shift_convolution_identity l ρ hy h₁.1 h₁.2 hN ha, shift_convolution_identity l ρ hy h₂.1 h₂.2 hN ha,
    barycenter_eq_of_equivalent (Z := shifted_pair E' (span_scaled_element E E' s)) h.1 h.2]
  exact conditional_expectation_is_contraction _ _ _

include hj hP hm

omit [W.IsDense] in
theorem approximation_error_bound_sieve_projection_bounds {Δ : Type} {X : product_finite_type → ZMod q} {A : product_finite_type → Δ} {V : product_finite_type → ℤ} {E : product_finite_type → ZMod (p ^ n)}
    (hX : uniform_random_variable X) (hi : Indep X A) (hV : measurable_wrt V A) (hE : measurable_wrt E A)
    (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (shift_label X fun ω => V ω - lift_vec_to_O E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (hi.mono (indep_self X) fun ω ω' e => ?_) fun ω => ⟨?_, ?_⟩
  · show V ω - lift_vec_to_O E ω = V ω' - lift_vec_to_O E ω'
    rw [hV ω ω' e, lift_vec_to_O, lift_vec_to_O, hE ω ω' e]
  · have h : ((p ^ n : ℕ) : ℤ) ∣ V ω - lift_vec_to_O E ω := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res ω, lift_vec_to_O, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    exact (pow_dvd_pow (p : ℤ) hj).trans (by exact_mod_cast h)
  · have := lift_in_range E ω
    have := size ω
    have := two_pow_q_leq_C (p := p) (n := n)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith

omit [W.IsDense] in
private theorem linear_combination_error_bound {s : ℕ} (hs : s ≤ p) {E E' : product_finite_type → ZMod (p ^ n)} {Y : product_finite_type → ZMod q}
    (hY : uniform_random_variable Y) (hi : Indep Y (shifted_pair E E')) :
    dist (yo (shift_label Y fun ω => (lift_vec_to_O E ω + s * lift_vec_to_O E' ω) - lift_vec_to_O (span_scaled_element E E' s) ω)) (yo Y) ≤ δ := by
  refine approximation_error_bound_sieve_projection_bounds hj hP hm hY hi (fun ω ω' e => ?_) (interpolation_is_nonvanishing E E' s) (fun ω => by simp [lift_vec_to_O, span_scaled_element])
    fun ω => ?_
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    simp only [lift_vec_to_O, h₁, h₂]
  · have := lift_in_range E ω
    have h' := lift_in_range E' ω
    have : (s : ℝ) * lift_vec_to_O E' ω ≤ (p : ℝ) ^ (n + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast hs) h'.2.le h'.1 (Nat.cast_nonneg p)
    have := two_pow_q_leq_C (p := p) (n := n)
    have := (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    push_cast
    constructor <;> nlinarith

include hy
theorem shift_satisfies_delta_condition : approx_pair_shift_probabilistic_independence_bounds_2 (ρ * δ) (construct_height_function l ρ yo : (product_finite_type → ZMod (p ^ n)) → W.M.F) fun E => l • kernel_quotient_path_construction W E := by
  intro E E' hu
  obtain ⟨X, hX, h_not_in_ideal_3⟩ := exists_independent_rename (ZMod q) hu.1
  obtain ⟨-, h_k_exists_2, h_idempotent⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have h₂ : uniform_random_variable (shift_label X fun ω => -lift_vec_to_O E' ω) ∧ Indep (shift_label X fun ω => -lift_vec_to_O E' ω) (shifted_pair E E') :=
    indep_preserved_under_composition hX h_not_in_ideal_3 fun c => -(c.2.val : ℤ)
  have hY : uniform_random_variable (shift_label (shift_label X fun ω => -lift_vec_to_O E' ω) fun ω => -lift_vec_to_O E ω) ∧
      Indep (shift_label (shift_label X fun ω => -lift_vec_to_O E' ω) fun ω => -lift_vec_to_O E ω) (shifted_pair E E') :=
    indep_preserved_under_composition h₂.1 h₂.2 fun c => -(c.1.val : ℤ)
  have p₁ := interpolation_preserves_independence 1 hu hX h_not_in_ideal_3
  have p₂ := independence_of_combined_map h₂.1 h₂.2 ⟨independent_family_measure.indep_fst hu, h_idempotent⟩ (indep_left E E')
  have le_add_dup : is_nonpositive_on_special_set (l • kernel_quotient_path_construction W E') := (loc_implies_of_construction h_k_exists_2.1).smul l
  have fa : stabilizer_of_coloring E' (l • kernel_quotient_path_construction W E') := scalar_mul_preserves_vanishing (W_Z_satisfies_predicate h_k_exists_2.1) l
  have h := mutual_relation_under_perturbation E' X fun e : ZMod (p ^ n) => ((-(e.val : ℤ) : ℤ) : ZMod q)
  rw [show (fun ω => E ω + E' ω) = span_scaled_element E E' 1 from funext fun ω => by simp [span_scaled_element],
    op_commutativity _ (l • kernel_quotient_path_construction W E'), op_commutativity _ (l • kernel_quotient_path_construction W E')]
  refine (interpolation_distance_bound_sieve_projection_bounds hy l ρ 1 p₁ p₂ le_add_dup fa).trans ?_
  have f₁ := orthogonality_of_shifted_terms l ρ hy p₁.1
  have f₂ := orthogonality_of_shifted_terms l ρ hy p₂.1
  rw [psi_alpha, psi_alpha, indep_mixture_commutativity p₁.2 le_add_dup fa f₁.1 f₁.2, indep_mixture_commutativity p₂.2 le_add_dup fa f₂.1 f₂.2, ← smul_dist_add, ← smul_dist_add,
    ← (indep_pair_map_add_and_orthogonal (p₁.2.mono (indep_self E') (indep_left _ _))).1,
    ← (indep_pair_map_add_and_orthogonal (p₂.2.mono (indep_self E') (indep_left _ _))).1, W_eq_of_mutual_equiv h.2 h.1]
  refine (add_left_lipschitz _ _ _).trans ?_
  rw [normed_smul_metric_space.dist_smul_nnreal]
  refine mul_le_mul_of_nonneg_left ?_ ρ.2
  convert linear_combination_error_bound hj hP hm (Fact.out : p.Prime).one_lt.le hY.1 hY.2 using 3
  funext ω
  simp only [shift_label]
  push_cast
  ring

theorem shift_by_p_distance_bound {E E' : product_finite_type → ZMod (p ^ n)} (hu : uniform_random_variable (shifted_pair E E')) :
    dist (ρ • epsilon_bound_v2 η lam • T.G j E' ⊞₂ construct_height_function l ρ yo (span_scaled_element E E' p))
      (ρ • epsilon_bound_v2 η lam • T.G j E' ⊞₂ construct_height_function l ρ yo E) ≤ 2 * (ρ * δ) := by
  obtain ⟨X, hX, h_not_in_ideal_3⟩ := exists_independent_rename (ZMod q) hu.1
  obtain ⟨-, h_k_exists_2, h_idempotent⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  have h₁ := indep_preserved_under_composition hX h_not_in_ideal_3 fun c => -(c.1.val : ℤ)
  have hY : uniform_random_variable (shift_label (shift_label X fun ω => -lift_vec_to_O E ω) fun ω => -(p * lift_vec_to_O E' ω)) ∧
      Indep (shift_label (shift_label X fun ω => -lift_vec_to_O E ω) fun ω => -(p * lift_vec_to_O E' ω)) (shifted_pair E E') :=
    indep_preserved_under_composition h₁.1 h₁.2 fun c => -(p * (c.2.val : ℤ))
  have p₁ := interpolation_preserves_independence p hu hX h_not_in_ideal_3
  have p₂ := independence_of_combined_map hX h_not_in_ideal_3 ⟨independent_family_measure.indep_fst hu, h_idempotent⟩ (indep_left E E')
  have output_satisfies := T.G_satisfies_property j hj.le
  have le_add_dup : is_nonpositive_on_special_set (ρ • epsilon_bound_v2 η lam • T.G j E') := ((output_satisfies.apply_satisfies E' h_k_exists_2).smul _).smul ρ
  have fa : stabilizer_of_coloring E' (ρ • epsilon_bound_v2 η lam • T.G j E') := scalar_mul_preserves_vanishing (scalar_mul_preserves_vanishing (output_satisfies.eqv.span_implies h_k_exists_2) _) ρ
  refine (interpolation_distance_bound_sieve_projection_bounds hy l ρ p p₁ p₂ le_add_dup fa).trans ?_
  have f₁ := orthogonality_of_shifted_terms l ρ hy p₁.1
  have f₂ := orthogonality_of_shifted_terms l ρ hy p₂.1
  rw [psi_alpha, psi_alpha, (dist_add_indep_eq p₁.2 le_add_dup fa f₁.1 f₁.2).2, (dist_add_indep_eq p₂.2 le_add_dup fa f₂.1 f₂.2).2,
    ← smul_dist_add, ← smul_dist_add,
    op_commutativity (epsilon_bound_v2 η lam • T.G j E'), op_commutativity (epsilon_bound_v2 η lam • T.G j E')]
  refine (add_left_lipschitz _ _ _).trans ?_
  rw [normed_smul_metric_space.dist_smul_nnreal, show 2 * ((ρ : ℝ) * δ) = ρ * (δ + δ) by ring]
  refine mul_le_mul_of_nonneg_left ((dist_triangle _ (yo (shift_label (shift_label X fun ω => -lift_vec_to_O E ω)
    fun ω => -(p * lift_vec_to_O E' ω)) ⊞₂ epsilon_bound_v2 η lam • T.G j E') _).trans
    (add_le_add ((add_left_lipschitz _ _ _).trans ?_)
      (hP.two _ E' (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h₁.1, h_k_exists_2, h₁.2.mono (indep_self _) (indep_right E E')⟩)))) ρ.2
  convert linear_combination_error_bound hj hP hm le_rfl hY.1 hY.2 using 3
  funext ω
  simp only [shift_label]
  push_cast
  ring

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
