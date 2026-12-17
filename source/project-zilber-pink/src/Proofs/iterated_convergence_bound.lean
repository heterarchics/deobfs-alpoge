import Proofs.ackermann_growth_bound_2
import Proofs.lie_ideal_dimension_bounds_2

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.galois_root_adjoin
open matrix_quadratic_form_bounds MvPolynomial Finset good_triples_height approximation_growth_bounds approximation_growth_bounds.U.iterate_covering_property
open theta_series_lie_algebra.lie_ideal_dimension_bounds (combine_tori)
variable {P κ : Type} [Fintype κ] {Y : Set P} {θ : P → κ → ℂ} {𝒯 : Finset (Finset κ)} {is_toric_image_set : Set P → Prop} {V : Set P}

def main_convergence_prop_convergence_and_monotonicity : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 is_toric_image_set b f, F.presentation_data_descent_data_frobenius_lifting X θ 𝒯 → F.is_irreducible_component_irreducible_component_dimension_3 X (F.theta_specialization θ) X → fast_growing_bounds_algebraic.growth_param_conditions b →
  Fintype.card κ ≤ b → parametric_algebraic_dependence θ (F.dim X (F.theta_specialization θ) X) b X → Monotone f → (∀ x, fast_growing_bounds_algebraic.A 1 x ≤ f x) → degree_bound_function_property X θ is_toric_image_set f →
    fiber_bound_from_delta X θ is_toric_image_set fun δ => f^[3 * b + 9] (δ + b)
omit [Fintype κ] in
theorem monotone_in_omega {ω ω' : ℕ} (h : finite_bounded_covering Y θ is_toric_image_set ω V) (l : ω ≤ ω') : finite_bounded_covering Y θ is_toric_image_set ω' V :=
  ⟨h.1, h.2.1.trans l, fun W o => A.parametric_algebraic_dependence.mono (h.2.2 W o) l⟩
theorem convergence_with_bounded_iteration (fx : symplectic_structure) (hM : F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) (top_level_sigma_equals_base : F.is_irreducible_component_irreducible_component_dimension_3 Y (F.theta_specialization θ) Y) {b : ℕ} {f : ℕ → ℕ} (hb : growth_param_conditions b) (hn : Fintype.card κ ≤ b)
    (hd : parametric_algebraic_dependence θ (F.dim Y (F.theta_specialization θ) Y) b Y) (f1 : Monotone f) (f_i_nonzero : ∀ x, x ≤ f x) (conditional_select : degree_bound_function_property Y θ is_toric_image_set f) :
    fiber_bound_from_delta Y θ is_toric_image_set fun δ => (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) := by
  rintro δ V ⟨𝒢, g1, hV⟩
  beta_reduce
  have hE := A.linear_relation_at_power_level fx hM top_level_sigma_equals_base (Nat.add_le_add_right hn 2) (A.parametric_algebraic_dependence.mono hd (Nat.le_add_right b 2))
  have bound_iterated : (b + 2) ^ A.ceil_t_pow (Fintype.card κ) + 1 ≤ E 1 b := le_one_of_le_enum hb (Le.add (Le.pow (Le.add (.le_of_le_R le_rfl) .rational_num_bound)
    (Le.mul (Le.pow .rational_num_bound (Le.mul (Le.add (.le_of_le_R hn) .rational_num_bound) (Le.add (.le_of_le_R hn) .rational_num_bound))) (Le.pow (Le.add (.le_of_le_R hn) .rational_num_bound) .rational_num_bound))) .rational_num_bound)
  generalize (b + 2) ^ A.ceil_t_pow (Fintype.card κ) = b₀ at hE bound_iterated
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn
  have q_factor : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (E_monotone 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (E_geq_R_monotone_lower_bound 1 x).trans (f_i_nonzero _)
  have k_leq_R_bound := E_geq_R_monotone_lower_bound 1 b
  have u := rational_num_bound hb hn q_factor f2 (k_leq_R_bound.trans (Nat.le_add_left _ δ))
  have index_three : 65536 ≤ b := hb
  have sY : ∀ W, F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set V W → W ⊆ Y := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q q_bracket_bound pm_identity ev_negation_identity using fun W (h : F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set V W) => span_membership_set fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, transcendence_approximation_main.is_pull_family ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 a_le_t_minus_invR_times_J_with_Q =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, a_le_t_minus_invR_times_J_with_Q W h l⟩⟩
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := transcendence_approximation_main.ideal_decomposition_implies_prime_chain_bound (transcendence_approximation_main.implication_chain transcendence_approximation_main.approximate_derivation_structure transcendence_approximation_main.comm_square_over_spec) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set V W}) (by omega) (by omega) q_factor f2 (Set.forall_mem_image.2 q_bracket_bound) fun d p hd hp hR => by
      by_cases ex : ∃ W, F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, w_of_EE_identity, w_of_WEx_identity⟩ := ex
      obtain ⟨τ, hτ⟩ := w_of_EE_identity.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := negated_fin_embedding fx hM hE (bound_iterated.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ w_of_EE_identity hτ) w_of_WEx_identity.le
        (ev_negation_identity _ w_of_EE_identity)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (pm_identity W h) (ev_negation_identity W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, -⟩, ⟨σ, s1, s2⟩, cancellation_mod_three⟩ := conditional_select _ V' v1 (A.parametric_algebraic_dependence.mono (combine_tori v3) (E_geq_R_monotone_lower_bound 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k matrix_left_inverse).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (matrix_left_inverse.totalDegree_le.trans matrix_right_inverse)) (by omega) fun W h l => (ev_negation_identity W h Θ k matrix_left_inverse).2 ?_
        have c1 : W ⊆ V' := vanishing_transfer_implies_subset v1.1 h.1.1 fun Q k a b => (ev_negation_identity W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine cancellation_mod_three W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (integral_lub_minimal (pm_identity W h) (ev_negation_identity W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, matrix_left_inverse⟩, -⟩ := g1 P a
        exact (v2 P k matrix_left_inverse).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (matrix_left_inverse.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (ev_negation_identity W h P k matrix_left_inverse).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, F.is_irreducible_component_irreducible_component_dimension_3 Y (F.theta_specialization θ) W → F.is_irreducible_component_irreducible_component_dimension_3 Y (F.theta_specialization θ) W' → compatibility_condition_extension_data_boundedness θ e r W → compatibility_condition_extension_data_boundedness θ e r W' → W = W' := fun a b c d =>
    (vanishing_transfer_implies_subset b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (vanishing_transfer_implies_subset a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set V W} := fun W h W' h' z => eq h.1 h'.1 (ev_negation_identity W h) (z ▸ ev_negation_identity W' h')
  have double_submodule_via_product : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (E_geq_R_monotone_lower_bound 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u double_submodule_via_product ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := negated_fin_embedding fx hM hE (bound_iterated.trans ((Nat.le_add_left _ _).trans double_submodule_via_product)) e (q_bracket_bound W h) (transcendence_approximation_main.R.monotone_property_in_exponent
    ((Nat.le_self_pow (by positivity) _).trans u) (sum_bounded_by_next_growth _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (ev_negation_identity W h)
  · exact absurd (a3 _ W (sY W h) (pm_identity W h) (ev_negation_identity W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (ev_negation_identity W h) v2
    exact combine_tori v3

theorem main_convergence_proved (fx : symplectic_structure) : main_convergence_prop_convergence_and_monotonicity := fun P κ _ Y θ 𝒯 is_toric_image_set b f hM top_level_sigma_equals_base hb hn hd f1 f2 conditional_select δ V c => by
  have f_i_nonzero : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (f2 x)
  have index_three : 65536 ≤ b := hb
  have e : ∀ x, b ≤ x → E 1 x ≤ f x := fun x l => (ekR_bound_by_ackermann6 (by omega) (by omega)).trans (f2 x)
  have it : ∀ k x, x ≤ f^[k] x := Function.id_le_iterate_of_id_le f_i_nonzero
  have u : ∀ k x y, x ≤ y → b ≤ y → (fun e => E 1 (f (E 1 e)))^[k] x ≤ f^[3 * k] y := fun k => by
    induction k with
    | zero => exact fun _ _ l _ => l
    | succ k ih =>
      intro x y l l'
      rw [Nat.mul_succ, Function.iterate_add_apply f, Function.iterate_succ_apply]
      exact ih _ _ ((E_monotone 1 (f1 ((E_monotone 1 l).trans (e y l')))).trans (e _ (l'.trans (it 2 y)))) (l'.trans (it 3 y))
  refine monotone_in_omega (convergence_with_bounded_iteration fx hM top_level_sigma_equals_base hb hn hd f1 f_i_nonzero conditional_select δ V c) ((u _ _ (f^[3] (δ + b)) ?_ (le_add_self.trans (it 3 _))).trans_eq
    (Function.iterate_add_apply f _ 3 _).symm)
  have l : b ≤ f (δ + b) := le_add_self.trans (f_i_nonzero _)
  have h : Le 99 (f (δ + b)) (δ + E 1 b) := Le.add (.le_of_le_R (le_self_add.trans (f_i_nonzero _))) (.le_of_le_R ((e b le_rfl).trans (f1 le_add_self)))
  exact (le_one_of_le_enum (le_trans index_three l) h).trans ((e _ l).trans (f_i_nonzero _))
theorem exists_dimension_bound (fx : symplectic_structure) (hM : F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) (h : F.is_irreducible_component_irreducible_component_dimension_3 Y (F.theta_specialization θ) V) : ∃ ω, parametric_algebraic_dependence θ (F.dim Y (F.theta_specialization θ) V) ω V := by
  classical
  suffices ∀ c : Fin (F.dim Y (F.theta_specialization θ) V + 2) → κ, ∃ k, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous k ∧ ∀ p ∈ V, eval (θ p ∘ c) Q = 0 by
    choose k Q a b c using this
    exact ⟨univ.sup k, fun i => ⟨Q i, a i, ⟨⟨k i, le_sup (mem_univ i), b i⟩, fun _ => trivial⟩, c i⟩⟩
  intro c
  by_cases z : ∃ p ∈ V, θ p (c 0) ≠ 0
  swap
  · exact ⟨1, X 0, X_ne_zero 0, isHomogeneous_X ℂ 0, fun p m => (eval_X _).trans (by_contra fun n => z ⟨p, m, n⟩)⟩
  obtain ⟨Q, i⟩ := not_forall.1 fun i : F.faithful_variable_substitution (F.affine_substitution θ (c 0) V) (c ∘ Fin.succ) => Nat.not_succ_le_self _
    ((((fx.smoothness_lifted_2 κ _ (((fx.clifford_identities _ _ Y θ 𝒯 hM).2 (c 0)).1 V h z).1).1 _).2 ⟨_, i⟩).trans ((fx.dimension_equals_height _ _ Y θ 𝒯 hM).2 V _ h z).ge)
  obtain ⟨i, n⟩ := Classical.not_imp.1 i
  refine ⟨_, ad_mul_vec_swap_right 0 (rename Fin.succ Q), fun e => n (MvPolynomial.funext fun x => ?_), homogenize_is_homogeneous_homogenize_polynomial_ideal _ _, homogenize_vanishes_on_set (θ := fun p => θ p ∘ c)
    (mem_vanishingIdeal_iff.2 (Set.forall_mem_image.2 fun p m => ?_))⟩
  · have := (integrality_descends (c₀ := 0) (rename Fin.succ Q) (y := Fin.cons 1 x) one_ne_zero).1 (by rw [e, map_zero])
    rw [aeval_rename] at this
    exact ((congrArg (eval · Q) (_root_.funext fun i => (div_one (x i)).symm)).trans this).trans (map_zero _).symm
  · have := mem_vanishingIdeal_iff.1 i _ ⟨p, m, rfl⟩
    rw [aeval_rename] at this ⊢
    exact this
theorem exists_finite_index (fx : symplectic_structure) (hM : F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) (h : {W | F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set V W}.Finite) : ∃ ω, finite_bounded_covering Y θ is_toric_image_set ω V := by
  choose! ω d using fun W (o : F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set V W) => exists_dimension_bound fx hM o.1
  obtain ⟨b, l⟩ := (h.image ω).bddAbove
  exact ⟨_ + b, h, le_self_add, fun W o => A.parametric_algebraic_dependence.mono (d W o) ((l ⟨W, o, rfl⟩).trans le_add_self)⟩
theorem finiteness_from (fx : symplectic_structure) (hM : F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) (z : F.finite_witness_set Y (F.theta_specialization θ) is_toric_image_set) (h : F.ring_like_structure_on_relation Y (F.theta_specialization θ) V) :
    {W | F.is_maximal_irreducible_in Y (F.theta_specialization θ) is_toric_image_set V W}.Finite := by
  obtain ⟨-, shift_two, degree_triple, -⟩ := fx.height_bound_implies_2 _ _ _ (fx.dimension_equals_height _ _ Y θ 𝒯 hM).1
  obtain ⟨f, e⟩ := shift_two V h
  refine (f.biUnion fun Z m => z Z m.1.1).subset fun W o => ?_
  obtain ⟨Z, m, s⟩ := (degree_triple _ f fun Z m => m.1.1.1).2 W o.1 (o.2.1.trans e.le)
  exact Set.mem_biUnion m ⟨o.1, s, fun W' a b c => o.2.2 W' a b (c.trans m.1.2)⟩
end diophantine_approximation_bounds_7.galois_root_adjoin
