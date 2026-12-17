import Proofs.fisher_metric_correction
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology derivation_frame_existence
open Matrix hiding vec
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.local_trivialization_transition
variable {n N N' k r : ℕ} {J : Type}

theorem scaled_y0 {G : E k → J → hermitian_complex_structure N'} {O : Set (E k)} {Z : E k → compact_riemannian_manifold_data n} {ε : ∀ t, (Z t).M → sq_matrix N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {A c₀ c φ Q} (m : trivialization_compatibility_data G O Z ε s Φ A c₀ c φ Q) (t : O) {x : (Z s).M}
    (hx : x ∈ c₀.source) (h : (c₀ x, t.1) ∈ A) :
    Q (φ (c₀ x, t), t) ∈ span_set (G t) ∧ ε t (Φ t x) = proj_comp_distrib (Q (φ (c₀ x, t), t)) := by
  obtain ⟨e, p, -⟩ := m.eq t _ h
  rw [c₀.left_inv hx] at e p
  obtain ⟨-, a, b, -⟩ := p.2.self_of_nhds
  rw [(c t).left_inv p.1, e] at b
  rw [e] at a
  exact ⟨a, b.symm⟩

theorem F_b_relation {G : E k → J → hermitian_complex_structure N'} {O : Set (E k)} {Z : E k → compact_riemannian_manifold_data n} {ε : ∀ t, (Z t).M → sq_matrix N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} (hs : s ∈ O) (hΦ : Φ ⟨s, hs⟩ = Homeomorph.refl _)
    (mv : ∀ x, ∃ A c₀ c φ Q, trivialization_compatibility_data G O Z ε s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ A)
    (e : ∀ t, Fin r → (Z t).M → sq_matrix N) (tr : ∀ a b : E N, inner_product_def a b ≠ 0 → trace (proj_comp_distrib a * proj_comp_distrib b) ≠ 0)
    (H : ∀ x ∈ span_set (G s), ∃ T : Fin r → E N' × E k → E N,
      (∀ i, ContinuousAt (T i) (x, s) ∧ inner_product_def (T i (x, s)) (T i (x, s)) ≠ 0) ∧ ∀ᶠ q in 𝓝 (x, s), q.2 ∈ O →
        q.1 ∈ span_set (G q.2) → ∀ z i, ε q.2 z = proj_comp_distrib q.1 → e q.2 i z = proj_comp_distrib (T i q)) :
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0 := by
  refine ((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => ∀ (ht : t ∈ O) i, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0) fun x _ => ?_).mono
      fun t h ht i x => h x trivial ht i
  obtain ⟨A, c₀, c, φ, Q, m, hx, hA⟩ := mv x
  obtain ⟨T, hT, ev⟩ := H _ (scaled_y0 m ⟨s, hs⟩ hx hA).1
  have homogeneous_dynamical_system_2 : ContinuousAt φ (c₀ x, s) := m.smooth.continuousOn.continuousAt (m.isOpen.mem_nhds hA)
  have box_theta_transform : ContinuousAt Q (φ (c₀ x, s), s) := (m.eq ⟨s, hs⟩ _ hA).2.2.2.1.continuousAt
  have nat_matrix_to_real : Tendsto (fun q : E n × E k => (Q (φ q, q.2), q.2)) (𝓝 (c₀ x, s)) (𝓝 (Q (φ (c₀ x, s), s), s)) :=
    (box_theta_transform.tendsto.comp (homogeneous_dynamical_system_2.tendsto.prodMk_nhds continuousAt_snd.tendsto)).prodMk_nhds continuousAt_snd.tendsto
  have var_index_eq : Tendsto (fun z : E k × (Z s).M => c₀ z.2) (𝓝 (s, x)) (𝓝 (c₀ x)) :=
    (c₀.continuousAt hx).tendsto.comp continuousAt_snd.tendsto
  have nat_index_eq : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    var_index_eq.prodMk_nhds continuousAt_fst.tendsto
  have pair_two_eq_add : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, s)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    var_index_eq.prodMk_nhds tendsto_const_nhds
  have ci : Continuous fun q : E N × E N => inner_product_def q.1 q.2 := by
    unfold inner_product_def
    fun_prop
  have pair_three_eq_mul : ∀ᶠ z : E k × (Z s).M in 𝓝 (s, x), ∀ i,
      inner_product_def (T i (Q (φ (c₀ z.2, s), s), s)) (T i (Q (φ (c₀ z.2, z.1), z.1), z.1)) ≠ 0 :=
    eventually_all.2 fun i => ((ci.tendsto _).comp (((hT i).1.tendsto.comp (nat_matrix_to_real.comp pair_two_eq_add)).prodMk_nhds
      ((hT i).1.tendsto.comp (nat_matrix_to_real.comp nat_index_eq)))).eventually_ne (hT i).2
  filter_upwards [pair_three_eq_mul, (nat_matrix_to_real.comp nat_index_eq).eventually ev, (nat_matrix_to_real.comp pair_two_eq_add).eventually ev, nat_index_eq.eventually (m.isOpen.mem_nhds hA),
    pair_two_eq_add.eventually (m.isOpen.mem_nhds hA), continuousAt_snd.tendsto.eventually (c₀.open_source.mem_nhds hx)]
    with z a box_power box_scalar_multiple d1 d2 hz ht i
  obtain ⟨p1, field_extension_valuation_closure⟩ := scaled_y0 m ⟨z.1, ht⟩ hz d1
  obtain ⟨p2, existence_of_t_and_pi⟩ := scaled_y0 m ⟨s, hs⟩ hz d2
  rw [hΦ] at existence_of_t_and_pi
  have f1 : e z.1 i (Φ ⟨z.1, ht⟩ z.2) = _ := box_power ht p1 _ i field_extension_valuation_closure
  have f2 : e s i z.2 = _ := box_scalar_multiple hs p2 _ i existence_of_t_and_pi
  rw [f1, f2]
  exact tr _ _ (a i)

end ideal_saturation_main_theorems.spectral_sl2_analytic.local_trivialization_transition
