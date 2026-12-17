import Proofs.equiv_polynomial_axioms
import Proofs.measurable_composition_laws

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.measurability_and_transfer
namespace surjectivity_from_section
abbrev period_lift_condition (N p a : ℕ) : Type := Fin N × (Fin a → Fin p → Fin N)
section
variable {N p a : ℕ} {J : Type} (e : ℕ) (G : J → exponential_map_posdef N ℂ) (q : period_lift_condition N p a → exponential_map_posdef N ℂ) (x : Fin N → ℂ) (w : Fin p × Fin N → ℂ)
def cycle_depth_indicator (u u' : period_lift_condition N p a) : ℂ := x u'.1 ^ e * (∏ t, (Matrix.of fun i j => w (i, u'.2 t j)).det) * eval x (q u)
def symmetry_condition : Prop := (∀ v : Fin p × J, ∑ m, eval x (pderiv m (G v.2)) * w (v.1, m) = 0) → ∀ v : period_lift_condition N p a × period_lift_condition N p a, cycle_depth_indicator e q x w v.1 v.2 = cycle_depth_indicator e q x w v.2 v.1
def etale_lifting : Prop := valuation_ring_structure G x → (¬ ∀ u, eval x (q u) = 0) ∧ ∀ w, symmetry_condition e G q x w
def uniform_bounded_choice (D : ℕ) : Prop := (∀ u, (q u).IsHomogeneous D) ∧ ∀ x, etale_lifting e G q x
end
theorem callahan_height {N : ℕ} {J : Type} (n a b e : ℕ) (G : J → exponential_map_posdef N ℂ) : differential_relation_property n a b e G ↔
    ∃ q : period_lift_condition N (n + 1) a → exponential_map_posdef N ℂ, (∀ u, (q u).totalDegree ≤ e + a * (n + 1) + b) ∧ uniform_bounded_choice e G q (e + a * (n + 1) + b) :=
  ⟨fun ⟨γ, h1, h2⟩ => ⟨fun u => γ u.1 u.2, fun _ => (h1 _ _).totalDegree_le, fun _ => h1 _ _, fun x p => ⟨fun z => (h2 x p).1.elim fun l ⟨S, s⟩ => s (z (l, S)),
    fun w t v => (h2 x p).2 (fun i m => w (i, m)) (fun i j => t (i, j)) v.1.1 v.2.1 v.1.2 v.2.2⟩⟩,
  fun ⟨q, _, h1, h2⟩ => ⟨fun l S => q (l, S), fun _ _ => h1 _, fun x p => ⟨(not_forall.1 (h2 x p).1).elim fun u s => ⟨u.1, u.2, s⟩,
    fun w t l l' S S' => (h2 x p).2 (fun u => w u.1 u.2) (fun u => t u.1 u.2) ((l, S), (l', S'))⟩⟩⟩
structure graded_data_structure (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {J : Γ.α → Type} [∀ z, has_injective_code (J z)] {N p a : Γ.α → ℕ} (e : Γ.α → ℕ) (G : ∀ z, J z → exponential_map_posdef (N z) ℂ) (q : ∀ z, period_lift_condition (N z) (p z) (a z) → exponential_map_posdef (N z) ℂ) : Prop where
  t : adic_completion_fundamentals Γ J
  N : prime_ideal_with_homogeneous_conditions Γ N
  p : prime_ideal_with_homogeneous_conditions Γ p
  a : prime_ideal_with_homogeneous_conditions Γ a
  e : prime_ideal_with_homogeneous_conditions Γ e
  G : approximation_transfer_3 Γ G
  q : approximation_transfer_3 Γ q
variable (K : full_closure_structure) (M : uniform_bound_properties) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, has_injective_code (J z)] {N p a e : Γ.α → ℕ} {G : ∀ z, J z → exponential_map_posdef (N z) ℂ}
  {q : ∀ z, period_lift_condition (N z) (p z) (a z) → exponential_map_posdef (N z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {w : ∀ z, Fin (p z) × Fin (N z) → ℂ}
include K
theorem galois_bound_implies_main (m : homogeneous_injective_system Γ Δ σ) (h : approximation_transfer_3 Γ G) {j : ∀ b, J (σ b)} (hj : flatness_data Δ j) : transcendence_period_bounds Δ fun b => G (σ b) (j b) := (analytic_shift K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem pullback_preserves_family (m : homogeneous_injective_system Γ Δ σ) (h : approximation_transfer_3 Γ G) : approximation_transfer_3 Δ fun b => G (σ b) := (galois_bound_implies_main K (relation_compose K m (left_projection_relation K Δ fun b => J (σ b))) h (snd_on_left_injection K Δ fun b => J (σ b)) :)
theorem eval_composition_with_selector (h : approximation_transfer_3 Γ G) {j : ∀ b, J b} (hj : flatness_data Γ j) : transcendence_period_bounds Γ fun b => G b (j b) := (galois_bound_implies_main K (K.mor Γ J).1 h hj :)
theorem pointwise_triple_operation (hN : prime_ideal_with_homogeneous_conditions Γ N) (hp : prime_ideal_with_homogeneous_conditions Γ p) (ha : prime_ideal_with_homogeneous_conditions Γ a) : adic_completion_fundamentals Γ fun z => period_lift_condition (N z) (p z) (a z) := fin_suffix K (filtered_measure K hN) (morphism_to_option_family K (morphism_to_option_family K (filtered_measure K hN) hp) ha)
theorem graded_data_structure.power_basis_from_adjoin (h : graded_data_structure Γ e G q) (m : homogeneous_injective_system Γ Δ σ) : graded_data_structure Δ (fun b => e (σ b)) (fun b => G (σ b)) fun b => q (σ b) :=
  ⟨indexed_family_pullback_along_sigma K m h.t, natural_transform_pullback_morphism K m h.N, natural_transform_pullback_morphism K m h.p, natural_transform_pullback_morphism K m h.a, natural_transform_pullback_morphism K m h.e, (pullback_preserves_family K m h.G :), (pullback_preserves_family K m h.q :)⟩
theorem perm_from_sum_elim (h : graded_data_structure Γ e G q) (hx : vec_2 Γ x) (hw : vec_2 Γ w) {v : ∀ z, Fin (p z) × J z} (ratio_le_sum_cross : flatness_data Γ v) : formula_in_context Γ fun z => ∑ m, eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m) = 0 := by
  have g : transcendence_period_bounds Γ fun z => G z (v z).2 := eval_composition_with_selector K h.G (measurable_pair_projections K ratio_le_sum_cross).2
  have r : vec_2 Γ fun z m => w z ((v z).1, m) := measurable_partial_application K hw (measurable_pair_projections K ratio_le_sum_cross).1
  have s : vec_2 Γ fun z m => eval (x z) (pderiv m (G z (v z).2)) := measurable_dependent_composition_criterion K fun _ _ m _ hi => by
    have y := filtered_measure K (natural_transform_pullback_morphism K m h.N)
    have g' := analytic_shift K m g
    have x' := analytic_shift_preservation K m hx
    have d := measurable_pderiv_polynomial K y g' hi
    exact (approx_eq_base_case K y d x' :)
  exact eq K (K.morphism_encodability_closure.2.2.2 Γ _ (filtered_measure K h.N) (fun z m => eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m)) (sigma_fst_U K s r)).1 (constant_bound_in_T K Γ)
include M
theorem matrix_determinant_property (hp : prime_ideal_with_homogeneous_conditions Γ p) (hw : vec_2 Γ w) {S : ∀ z, Fin (p z) → Fin (N z)} (hS : flatness_data Γ S) : bounded_degree_condition_witness_weighted_valuation Γ fun z => (Matrix.of fun i j => w z (i, S z j)).det :=
  M.2.2.2 Γ p (fun z u => w z (u.1, S z u.2)) hp (measurable_dependent_composition_criterion K fun _ _ m _ hu => (analytic_apply_shift K m hw (vec_val_pair K (measurable_pair_projections K hu).1 (measurable_apply_x K (value_function_pullback_along_sigma K m hS) (measurable_pair_projections K hu).2)) :))
theorem sd (h : graded_data_structure Γ e G q) (hx : vec_2 Γ x) (hw : vec_2 Γ w) {u u' : ∀ z, period_lift_condition (N z) (p z) (a z)} (hu : flatness_data Γ u) (hu' : flatness_data Γ u') : bounded_degree_condition_witness_weighted_valuation Γ fun z => cycle_depth_indicator (e z) (q z) (x z) (w z) (u z) (u' z) := by
  have r : flatness_data Γ fun z => (u' z).2 := (measurable_pair_projections K hu').2
  have s : vec_2 Γ fun z t => (Matrix.of fun i j => w z (i, (u' z).2 t j)).det := measurable_dependent_composition_criterion K fun _ _ m _ ht => (matrix_determinant_property K M (natural_transform_pullback_morphism K m h.p) (analytic_shift_preservation K m hw) (measurable_apply_x K (value_function_pullback_along_sigma K m r) ht) :)
  exact sigma_fst_U K (sigma_fst_U K (power_sum_product_bound K (approx_of_leq_R K hx (measurable_pair_projections K hu').1) h.e) (K.morphism_encodability_closure.2.2.2 Γ _ (filtered_measure K h.a) _ s).2.1) (approx_eq_base_case K (filtered_measure K h.N) (eval_composition_with_selector K h.q hu) hx)
variable [∀ z, Fintype (J z)]
theorem box_power (h : graded_data_structure Γ e G q) (hx : vec_2 Γ x) (hw : vec_2 Γ w) : formula_in_context Γ fun z => symmetry_condition (e z) (G z) (q z) (x z) (w z) := by
  have y := pointwise_triple_operation K h.N h.p h.a
  have s : formula_in_context Γ fun z => ∀ v : Fin (p z) × J z, ∑ m, eval (x z) (pderiv m (G z v.2)) * w z (v.1, m) = 0 :=
    forall_measurable K (fin_suffix K (filtered_measure K h.p) h.t) fun _ _ m _ ratio_le_sum_cross => (perm_from_sum_elim K (h.power_basis_from_adjoin K m) (analytic_shift_preservation K m hx) (analytic_shift_preservation K m hw) ratio_le_sum_cross :)
  have r : formula_in_context Γ fun z => ∀ v : period_lift_condition (N z) (p z) (a z) × period_lift_condition (N z) (p z) (a z), cycle_depth_indicator (e z) (q z) (x z) (w z) v.1 v.2 = cycle_depth_indicator (e z) (q z) (x z) (w z) v.2 v.1 :=
    forall_measurable K (fin_suffix K y y) fun _ _ m _ ratio_le_sum_cross => (eq K (sd K M (h.power_basis_from_adjoin K m) (analytic_shift_preservation K m hx) (analytic_shift_preservation K m hw) (measurable_pair_projections K ratio_le_sum_cross).1 (measurable_pair_projections K ratio_le_sum_cross).2)
      (sd K M (h.power_basis_from_adjoin K m) (analytic_shift_preservation K m hx) (analytic_shift_preservation K m hw) (measurable_pair_projections K ratio_le_sum_cross).2 (measurable_pair_projections K ratio_le_sum_cross).1) :)
  exact implies_of_pred K s r
theorem box_scalar_multiple (pf : equiv_ring_operations_closed) (h : graded_data_structure Γ e G q) (hx : vec_2 Γ x) : formula_in_context Γ fun z => etale_lifting (e z) (G z) (q z) (x z) := by
  have s : formula_in_context Γ fun z => ∀ u, eval (x z) (q z u) = 0 :=
    forall_measurable K (pointwise_triple_operation K h.N h.p h.a) fun Δ _ m _ hu => (eq K (approx_eq_base_case K (filtered_measure K (natural_transform_pullback_morphism K m h.N)) (galois_bound_implies_main K m h.q hu) (analytic_shift_preservation K m hx)) (constant_bound_in_T K Δ) :)
  have r : formula_in_context Γ fun z => ∀ w, symmetry_condition (e z) (G z) (q z) (x z) w := to_algebra_object K (fin_suffix K (filtered_measure K h.p) (filtered_measure K h.N)) fun _ _ m _ hw => (box_power K M (h.power_basis_from_adjoin K m) (analytic_shift_preservation K m hx) hw :)
  have c : formula_in_context Γ fun z => valuation_ring_structure (G z) (x z) := mem_2 K (filtered_measure K h.N) (S := fun z => {x | valuation_ring_structure (G z) x}) (pf.2 Γ J h.t N G h.N h.G).1 hx
  exact implies_of_pred K c (and_of_pred K (analytic_not K s) r)
theorem card_le_two_pow_threshold (coeff_lift_surjective : equiv_main_axioms) (pf : equiv_ring_operations_closed) (h : graded_data_structure Γ e G q) {D : Γ.α → ℕ} (hD : prime_ideal_with_homogeneous_conditions Γ D) : formula_in_context Γ fun z => uniform_bounded_choice (e z) (G z) (q z) (D z) := by
  have s : formula_in_context Γ fun z => ∀ u, (q z u).IsHomogeneous (D z) := forall_measurable K (pointwise_triple_operation K h.N h.p h.a) fun Δ _ m _ hu =>
    have k := coeff_lift_surjective.1 Δ _ (filtered_measure K (natural_transform_pullback_morphism K m h.N))
    ((k.2 _ _ _ (k.1 (fun _ _ => 0) (constant_bound_in_T K _)) (galois_bound_implies_main K m h.q hu) (natural_transform_pullback_morphism K m hD)).2.2.1 :)
  have r : formula_in_context Γ fun z => ∀ x, etale_lifting (e z) (G z) (q z) x := to_algebra_object K (filtered_measure K h.N) fun _ _ m _ hx => (box_scalar_multiple K M pf (h.power_basis_from_adjoin K m) hx :)
  exact and_of_pred K s r
end surjectivity_from_section
open surjectivity_from_section in
theorem main_implication_chain_main_implication_chain_5_7 : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_divisibility_property := fun f coeff_lift_surjective pf Γ J _ _ t N G hN hG n a b e hn ha hb he => by
  have K := f.tofull_closure_structure
  have hp : prime_ideal_with_homogeneous_conditions Γ fun z => n z + 1 := nat_val_add K hn (const_nat_is_pred 1)
  have hD : prime_ideal_with_homogeneous_conditions Γ fun z => e z + a z * (n z + 1) + b z := nat_val_add K (nat_val_add K he (nat_val_mul K ha hp)) hb
  exact pred_iff_subst (coeff_lift_surjective.2.2 Γ _ (pointwise_triple_operation K hN hp ha) N _ (fun z q => uniform_bounded_choice (e z) (G z) q (e z + a z * (n z + 1) + b z)) hN hD fun _ _ q m hq =>
    (card_le_two_pow_threshold K f.more coeff_lift_surjective pf ⟨indexed_family_pullback_along_sigma K m t, natural_transform_pullback_morphism K m hN, natural_transform_pullback_morphism K m hp, natural_transform_pullback_morphism K m ha, natural_transform_pullback_morphism K m he, (pullback_preserves_family K m hG :), hq⟩ (natural_transform_pullback_morphism K m hD) :)) fun z => callahan_height _ _ _ _ _
end ideal_saturation_main_theorems.E
