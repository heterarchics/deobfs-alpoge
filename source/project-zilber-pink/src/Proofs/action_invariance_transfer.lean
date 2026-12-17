import Proofs.filtration_convergence_transfer
import Proofs.valuation_integral_closure

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {x y z : T.X} {g : T.G}

theorem relation_M_symmetric (h : m.congruent_mod_n V A x y) : m.congruent_mod_n V A y x := ⟨h.2.1, h.1, fun f a => (Valuation.map_sub_swap _ _ _).trans_lt (h.2.2 f a)⟩
theorem relation_M_transitive (h : m.congruent_mod_n V A x y) (k : m.congruent_mod_n V A y z) : m.congruent_mod_n V A x z := ⟨h.1, k.2.1, fun f a =>
  sub_add_sub_cancel (T.ev x f) (T.ev y f) _ ▸ Valuation.map_add_lt _ (h.2.2 f a) (k.2.2 f a)⟩
theorem ev_invariant_under_A {f : T.R} (a : g ∈ A) (b : f ∈ T.span_implies A) : T.ev (g • x) f = T.ev x f := by rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g f x, b g a]
theorem relation_left_action_invariance (l : g ∈ m.Γ) (a : g ∈ A) (h : m.congruent_mod_n V A x y) : m.congruent_mod_n V A (g • x) y := ⟨h.1.smul l, h.2.1, fun f b => by
  rw [ev_invariant_under_A a (m.mem_B_iff_mem_Galois_and_integral.1 b).1]; exact h.2.2 f b⟩
theorem conjugation_preserves_relation_power_series_valuation_galois (i : m.matroid_isomorphism V m g) (l : ∀ a ∈ A', g * a * g⁻¹ ∈ A) (h : m.congruent_mod_n V A' x y) : m.congruent_mod_n V A (g • x) (g • y) :=
  ⟨(i.2 x).2 h.1, (i.2 y).2 h.2.1, fun f b => by
    rw [← inv_inv g, ← rho_ev_commute, ← rho_ev_commute]
    refine h.2.2 _ (m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun a c => ?_, (m.mem_B_iff_mem_Galois_and_integral.1 ((i.1 _).1 ((rho_inv g f).symm ▸ m.mem_B_iff_mem_Galois_and_integral.2
      ⟨fun a c => (m.mem_B_iff_mem_Galois_and_integral.1 b).1 a (bot_le (a := A) c), (m.mem_B_iff_mem_Galois_and_integral.1 b).2⟩))).2⟩)
    rw [← rho_mul_graded_algebra_evaluation_complex, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, rho_mul_graded_algebra_evaluation_complex, (m.mem_B_iff_mem_Galois_and_integral.1 b).1 _ (l a c)]⟩
theorem is_rat_int_smul (h : m.rational_point_def algebraic_closure_Q_in_C x) (g : T.G) : m.rational_point_def algebraic_closure_Q_in_C (g • x) := fun i => by
  rw [← inv_inv g, ← rho_ev_commute]; exact mem_algebraicClosure_iff.2 (main_structure_graded_algebra_evaluation_complex.ev_is_algebraic_dense_approximation_module_transfer h _)
theorem conj_frame_map_up_to_sign {s : ℂˣ} (h : s • g • x = x) (η : T.G) : s • g • η • x = (g * η * g⁻¹) • x := by
  conv_rhs => rw [← h, T.mapped_G_satisfies_condition, ← mul_smul, inv_mul_cancel_right, mul_smul]

theorem den (to_transfer_data : convergence_or_escape_condition_transfer_structure_and_integral_closure) (wd : local_approximation_and_group_action) : nullstellensatz_closure := by
  intro T m m' V p κ κ' _ _ r r' g1 g2 r1 r2 cp x s δ Φ φ Δ 𝒦 𝒥 theta_specialization scaling_factor_existence iterate_f_bound gp fintype_index lv
  have le : m.Γ ≤ Δ := gp.inf.ge.trans inf_le_left
  have le' : m.Γ ≤ 𝒦 := gp.inf.ge.trans inf_le_right
  obtain ⟨analytic, fiber_norm_scaling⟩ := gp.top_divides_y0
  refine (to_transfer_data T m m' V p κ κ' r r' g1 g2 r1 r2 x s δ Φ φ Δ theta_specialization scaling_factor_existence iterate_f_bound le fun i η a =>
    ⟨((gp.jet_universe_contains_special_set i η a).1 0).imp fun _ b => ⟨b.1.1, b.2⟩, (gp.jet_universe_contains_special_set i η a).2⟩).resolve_right fun ⟨i, N, n0, h⟩ => ?_
  obtain ⟨η, a, b⟩ := gp.tower_one_lower_bound i N n0
  choose! c c1 c2 using fun η a => (gp.jet_universe_contains_special_set i η a).1 0
  obtain ⟨e, e0, e1⟩ : ∃ e : ℕ → T.G, e 0 = η ∧ ∀ k, e (k + 1) = δ i * (c (e k) * e k) * (δ i)⁻¹ :=
    ⟨fun k => (fun η => δ i * (c η * η) * (δ i)⁻¹)^[k] η, rfl, fun k => Function.iterate_succ_apply' _ k η⟩
  have e2 : ∀ k, e k ∈ Δ ∧ e k * δ i ^ k * η⁻¹ ∈ 𝒦 := fun k => by
    induction k with
    | zero => exact ⟨e0 ▸ a, by simp [e0]⟩
    | succ k ih => exact ⟨e1 k ▸ c2 _ ih.1, by
        rw [e1, show δ i * (c (e k) * e k) * (δ i)⁻¹ * δ i ^ (k + 1) * η⁻¹ = δ i * c (e k) * (e k * δ i ^ k * η⁻¹) by rw [pow_succ']; group]
        exact mul_mem (mul_mem (gp.mem i) (le' (c1 _ ih.1).1)) ih.2⟩
  have h := h e (fun k => c (e k)) fun k => ⟨(e2 k).1, (c1 _ (e2 k).1).1, e1 k⟩
  obtain ⟨a', b'⟩ := e2 N
  rw [e0] at h
  generalize e N = η' at h a' b'
  obtain ⟨j₁, s1⟩ := gp.unit_from_truncation _ (inv_mem a') 0
  obtain ⟨j₂, s2⟩ := gp.unit_from_truncation _ a j₁
  obtain ⟨M, m0, cancellation_mod_three⟩ := gp.fin j₂
  obtain ⟨j₃, existence_bound_nat_param⟩ := gp.int _ a _ (inv_mem a') M m0
  obtain ⟨j₄, iterated_ack_right_bound⟩ := gp.unit_from_truncation _ (inv_mem a') (max j₃ j₂)
  obtain ⟨K, π, w, -, h_mu_property⟩ := g1.2
  obtain ⟨γ, t1, t2⟩ := h_mu_property.exists_group_element_scaling ⟨(lv j₄).1.1, (lv j₄).1.2.1, (lv j₄).1.2.2⟩ (relation_M_symmetric h)
  have sum_bounded_by_next_growth := conjugation_preserves_relation_power_series_valuation_galois (A := m.Γ ⊓ 𝒥 (max j₃ j₂)) (A' := m.Γ ⊓ 𝒥 j₄) (iterate_f_bound _ (inv_mem a')).1 (fun d q => ⟨gp.inf.le
    ⟨Δ.mul_mem (Δ.mul_mem (inv_mem a') (le q.1)) (inv_mem (inv_mem a')), (fiber_norm_scaling _).1 (iterated_ack_right_bound d q.2)⟩, iterated_ack_right_bound d q.2⟩) t2
  rw [inv_smul_smul, ← mul_smul, ← mul_smul] at sum_bounded_by_next_growth
  have opaque_implication_3 := Δ.mul_mem (Δ.mul_mem (inv_mem a') (le t1)) a
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = η'⁻¹ * γ * η := ⟨_, rfl⟩
  rw [← hσ] at sum_bounded_by_next_growth opaque_implication_3
  obtain ⟨l1, choice_q_H_pi_bound⟩ := lv (max j₃ j₂)
  obtain ⟨n1, shift_two⟩ := fiber_norm_scaling (max j₃ j₂)
  have fr := fun g y (a : g ∈ m.Γ) c => (h_mu_property.of_card_le_r (x := y) g1.1 l1.1 l1.2.1 choice_q_H_pi_bound a c).2
  have u : η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ ∈ 𝒦 := by
    rw [show η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ = (η' * δ i ^ N * η⁻¹)⁻¹ * γ by rw [hσ]; group]
    exact mul_mem (inv_mem b') (le' t1)
  have := existence_bound_nat_param γ t1 σ hσ (fun i => analytic (le_max_left j₃ j₂) ?_) i N u
  · refine b ?_
    rw [show η * δ i ^ N * η⁻¹ = η * σ * η⁻¹ * (η * ((δ i ^ N)⁻¹ * σ) * η⁻¹)⁻¹ by group]
    exact mul_mem ((fiber_norm_scaling _).1 (s2 _ (analytic (le_max_right j₃ j₂) (fr _ _ (gp.inf.le ⟨opaque_implication_3, this⟩) sum_bounded_by_next_growth)))) (inv_mem u)
  have k : ∀ n : ℕ, ∃ τ ∈ Δ, m.congruent_mod_n V (m.Γ ⊓ 𝒥 (max j₃ j₂)) (τ • x) x ∧ τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹ ∈ 𝒥 (max j₃ j₂) := fun n => by
    induction n with
    | zero => exact ⟨σ, opaque_implication_3, sum_bounded_by_next_growth, by simp⟩
    | succ n ih =>
      obtain ⟨τ, v1, v2, v3⟩ := ih
      obtain ⟨d, d1, d2⟩ := (gp.jet_universe_contains_special_set i τ v1).1 (max j₃ j₂)
      have f := (theta_specialization.fix.2 i).1
      have := wd T m m' V p κ κ' r r' g1 g2 r1 r2 cp _ _ _ _ _ ((d * τ) • x) x (theta_specialization.pf i) (fintype_index i) l1 choice_q_H_pi_bound
        (fun a q o => ⟨o, shift_two _ (gp.mem i) a q.2⟩) (is_rat_int_smul scaling_factor_existence _) scaling_factor_existence (mul_smul d τ x ▸ relation_left_action_invariance d1.1 d1 v2)
        (conj_frame_map_up_to_sign f _ ▸ ((iterate_f_bound _ d2).1.2 x).2 theta_specialization.fix.1) (f.symm ▸ theta_specialization.fix.1)
      rw [conj_frame_map_up_to_sign f, f] at this
      refine ⟨_, d2, this, ?_⟩
      rw [show δ i * (d * τ) * (δ i)⁻¹ * (δ i ^ (n + 1) * σ * (δ i ^ (n + 1))⁻¹)⁻¹ =
        δ i * (d * (τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹)) * (δ i)⁻¹ by rw [pow_succ']; group]
      exact shift_two _ (gp.mem i) _ (mul_mem d1.2 v3)
  obtain ⟨τ, v1, v2, v3⟩ := k M
  have := fr (τ * σ⁻¹) (σ • x) (gp.inf.le ⟨Δ.mul_mem v1 (inv_mem opaque_implication_3), by
    rw [show τ * σ⁻¹ = τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹ * δ i ^ M * (η'⁻¹ * (γ * (η * (δ i ^ M)⁻¹ * η⁻¹) * γ⁻¹) * η'⁻¹⁻¹) by
      rw [hσ]; group]
    exact 𝒦.mul_mem (𝒦.mul_mem (n1 v3) (pow_mem (gp.mem i) M)) ((fiber_norm_scaling 0).1 (s1 _ ((fiber_norm_scaling _).2 _ (le' t1) _ (s2 _ (inv_mem (cancellation_mod_three i))))))⟩)
    (by rw [← mul_smul, inv_mul_cancel_right]; exact relation_M_transitive v2 (relation_M_symmetric sum_bounded_by_next_growth))
  rw [show δ i ^ M * σ * (δ i ^ M)⁻¹ * σ⁻¹ = (τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹)⁻¹ * (τ * σ⁻¹) by group]
  exact mul_mem (inv_mem v3) this

end almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
