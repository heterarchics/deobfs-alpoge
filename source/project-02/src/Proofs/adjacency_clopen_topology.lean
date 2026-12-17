import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open bounded_height_framework.height_bound_conjectures_2.Order group_cocycle_and_valuation_axioms

private lemma locally_constant_is_clopen {X : Type} [TopologicalSpace X] {s : Set X}
    (h : ∀ x, ∀ᶠ y in 𝓝 x, (y ∈ s ↔ x ∈ s)) : IsClopen s := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact fun unique_derivation_implies_homogeneous_irreducibility => hx (hy.1 unique_derivation_implies_homogeneous_irreducibility)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [h x] with y hy
    exact hy.2 hx

section perm_preserves_agreement_sets

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma adjacency_reflexive (hC : isomorphism_relation_axioms) (ε : Fin (d + 2) → Sym2 V) : perm_preserves_agreement_sets 1 ε ε :=
  (hC _ _ ε).1

private lemma perm_preserves_agreement_sets.inv' (hC : isomorphism_relation_axioms) {ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.involution_group (d + 2))}
    (h : perm_preserves_agreement_sets φ ε ε') : perm_preserves_agreement_sets φ⁻¹ ε' ε :=
  ((hC _ _ ε).2.1 φ ε' h).1

private lemma perm_preserves_agreement_sets.trans' (hC : isomorphism_relation_axioms) {ε ε' ε'' : Fin (d + 2) → Sym2 V}
    {φ ψ : MulAut (Order.involution_group (d + 2))} (h : perm_preserves_agreement_sets φ ε ε') (h' : perm_preserves_agreement_sets ψ ε' ε'') :
    perm_preserves_agreement_sets (ψ * φ) ε ε'' :=
  ((hC _ _ ε).2.1 φ ε' h).2.1 ψ ε'' h'

end perm_preserves_agreement_sets

variable {k d : ℕ}

private lemma continuous_fst_component : Continuous (good_function_structure_probabilistic_independence_bounds.valid_frame_to_embedding : good_function_structure_probabilistic_independence_bounds k d → finite_dg_structure d) :=
  ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private def neighbor_set_def (Q : main_prop_structure k d) (u : good_function_structure_probabilistic_independence_bounds k d) : Set (good_function_structure_probabilistic_independence_bounds k d) := {x | ∃ β, perm_preserves_agreement_sets β (Q.ε x) (Q.ε u)}

private lemma epsilon_locally_related (hE : local_trivialization_and_monodromy_condition) (Q : main_prop_structure k (d + 2)) (x : good_function_structure_probabilistic_independence_bounds k (d + 2)) :
    ∀ᶠ y in 𝓝 x, perm_preserves_agreement_sets (Q.R.K x.valid_frame_to_embedding y.valid_frame_to_embedding) (Q.ε x) (Q.ε y) :=
  (hE k d Q).1 x

private lemma clopen_set_construction (hC : isomorphism_relation_axioms) (hE : local_trivialization_and_monodromy_condition) (Q : main_prop_structure k (d + 2)) (u : good_function_structure_probabilistic_independence_bounds k (d + 2)) :
    IsClopen (neighbor_set_def Q u) := by
  refine locally_constant_is_clopen fun x => ?_
  filter_upwards [epsilon_locally_related hE Q x] with y hy
  simp only [neighbor_set_def, mem_ofPred_eq]
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β * Q.R.K x.valid_frame_to_embedding y.valid_frame_to_embedding, perm_preserves_agreement_sets.trans' hC hy hβ⟩
  · rintro ⟨β, hβ⟩
    exact ⟨β * (Q.R.K x.valid_frame_to_embedding y.valid_frame_to_embedding)⁻¹, perm_preserves_agreement_sets.trans' hC (perm_preserves_agreement_sets.inv' hC hy) hβ⟩

private lemma no_universal_edge_cover (hW : cocycle_action_axioms) (hF : permutation_cycle_identities) (Q : main_prop_structure k (d + 2)) (u : good_function_structure_probabilistic_independence_bounds k (d + 2)) (v : Fin k) :
    ¬ring_like_structure_on_relation (Q.ε u) .univ v := by
  intro frame_derivative_formula
  have h_extra_13 : is_transitive_swap_config (Q.ε u) := (Q.edges u).1
  have cubic_diophantine_bound_for_helper_fn : ∀ w, ring_like_structure_on_relation (Q.ε u) .univ w := by
    intro w
    obtain ⟨m, hm⟩ := h_extra_13.2 v w
    obtain ⟨n, hn, hn1⟩ := frame_derivative_formula
    refine ⟨n, hn, ?_⟩
    have L := hW d (Fin k) (Q.ε u) v
    have h_offset_bound : transport_vertex (Q.ε u) v (involution_of_finset .univ ^ n) = v := by
      rw [← (L.2.2.2.2 (involution_of_finset .univ ^ n)).2.1, hn1, L.2.1]
    have e1 := ((L.2.2.2.2 (involution_of_finset .univ ^ n)).1 (involution_of_finset .univ ^ m)).2
    have e2 := ((L.2.2.2.2 (involution_of_finset .univ ^ m)).1 (involution_of_finset .univ ^ n)).2
    rw [h_offset_bound, hn1, one_mul] at e1
    rw [hm, ← pow_mul_comm, e1] at e2
    exact (mul_eq_left.mp e2.symm)
  have h := (hF d (Fin k) (Q.ε u) .univ h_extra_13.1).2 cubic_diophantine_bound_for_helper_fn
  have hc : 0 < orbit_cardinality (Q.ε u) (Finset.univ : Finset (Fin (d + 2))) := by
    unfold orbit_cardinality
    have : Nonempty (Quot fun v w => transport_vertex (Q.ε u) v (involution_of_finset (Finset.univ : Finset (Fin (d + 2)))) = w) :=
      ⟨Quot.mk _ ⟨0, Q.pos⟩⟩
    exact Nat.card_pos
  have hk := Q.genus_2
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

private def cocycle_on_clopen_set (Q : main_prop_structure k d) (u : good_function_structure_probabilistic_independence_bounds k d) (v : Fin k) (P : cocycle_action_structure (Q.ε u) v) (x y : good_function_structure_probabilistic_independence_bounds k d) : P.G :=
  open Classical in
  if x ∈ neighbor_set_def Q u ∧ y ∈ neighbor_set_def Q u then P.κ (Q.ε x) (Q.R.K x.valid_frame_to_embedding y.valid_frame_to_embedding) (Q.ε y) else 1

private lemma cocycle_continuity (hC : isomorphism_relation_axioms) (hE : local_trivialization_and_monodromy_condition) (Q : main_prop_structure k (d + 2)) (u : good_function_structure_probabilistic_independence_bounds k (d + 2))
    (v : Fin k) (P : cocycle_action_structure (Q.ε u) v) : cone_ring_condition (cocycle_on_clopen_set Q u v P) := by
  have sym_implies := clopen_set_construction hC hE Q u
  have hK := Q.R.cocycle
  refine ⟨fun x => ?_, fun x => ?_⟩
  · unfold cocycle_on_clopen_set
    split_ifs with h
    · rw [hK.1 x.valid_frame_to_embedding]
      exact ((P.f_is_additive (Q.ε x) h.1).2.1 1 (adjacency_reflexive hC _)).2 fun _ _ => rfl
    · rfl
  · by_cases hx : x ∈ neighbor_set_def Q u
    · have hKx : ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x',
          Q.R.K x.valid_frame_to_embedding x''.valid_frame_to_embedding = Q.R.K x'.valid_frame_to_embedding x''.valid_frame_to_embedding * Q.R.K x.valid_frame_to_embedding x'.valid_frame_to_embedding := by
        filter_upwards [(continuous_fst_component.tendsto x).eventually (hK.2 x.valid_frame_to_embedding)] with x' h'
        exact (continuous_fst_component.tendsto x').eventually h'
      filter_upwards [sym_implies.isOpen.mem_nhds hx, epsilon_locally_related hE Q x, hKx] with x' hx' hc1 hk
      filter_upwards [sym_implies.isOpen.mem_nhds hx', epsilon_locally_related hE Q x', hk] with x'' hx'' norm_inv_two_complex_le_one transfer_prop_a
      simp only [cocycle_on_clopen_set, hx, hx', hx'', and_self, ite_true]
      rw [transfer_prop_a]
      exact ((P.f_is_additive (Q.ε x) hx).1 _ _ hc1).1 _ _ norm_inv_two_complex_le_one
    · have hO := sym_implies.isClosed.isOpen_compl
      filter_upwards [hO.mem_nhds hx] with x' hx'
      filter_upwards [hO.mem_nhds hx'] with x'' hx''
      rw [Set.mem_compl_iff] at hx' hx''
      simp only [cocycle_on_clopen_set, hx, hx', hx'', and_false, ite_false, mul_one]

@[reducible] private def mul_action_prod_group (B G : Type) [Group G] : MulAction G (B × G) where
  smul g z := (z.1, z.2 * g⁻¹)
  one_smul z := by
    show (z.1, z.2 * (1 : G)⁻¹) = z
    simp
  mul_smul g h z := by
    show (z.1, z.2 * (g * h)⁻¹) = (z.1, z.2 * h⁻¹ * g⁻¹)
    simp [mul_assoc]

private lemma neighborhood_from_kernel {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hcov : @IsCoveringMap (B × G) B t _ Prod.fst)
    (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)) :
    letI := t; letI := mul_action_prod_group B G; valid_polarization_structure G (Prod.fst : B × G → B) univ := by
  let _ : TopologicalSpace (B × G) := t
  let _ : MulAction G (B × G) := mul_action_prod_group B G
  refine ⟨hcov.isCoveringMapOn, fun g => ?_, fun g z => rfl, fun x _ => ⟨(x, 1), rfl⟩, fun z z' _ hz => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨x, f⟩ := z
    show Tendsto (fun z : B × G => (z.1, z.2 * g⁻¹)) (𝓝 (x, f)) (𝓝 (x, f * g⁻¹))
    rw [hn, hn, tendsto_map'_iff]
    have e : ((fun z : B × G => (z.1, z.2 * g⁻¹)) ∘ fun x' => (x', K x x' • f)) =
        fun x' => (x', K x x' • (f * g⁻¹)) := by
      funext x'
      simp [smul_eq_mul, mul_assoc]
    rw [e]
    exact tendsto_map
  · obtain ⟨x, f⟩ := z
    obtain ⟨x', f'⟩ := z'
    have hx : x' = x := hz
    subst hx
    refine ⟨f'⁻¹ * f, ?_, fun g hg => ?_⟩
    · show (x', f * (f'⁻¹ * f)⁻¹) = (x', f')
      simp
    · have h2 : f * g⁻¹ = f' := congrArg Prod.snd (hg : (x', f * g⁻¹) = (x', f'))
      rw [← h2]
      group

private lemma local_cocycle_identity {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G)
    (t : TopologicalSpace (B × G)) (hn : ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x))
    (γ : ℝ → B × G) (hγ : @Continuous _ _ _ t γ) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = K (γ θ).1 (γ θ').1 * (γ θ).2 := by
  have hmem : range (fun x' => (x', K (γ θ).1 x' • (γ θ).2)) ∈ @nhds _ t (γ θ) := by
    have e := hn (γ θ).1 (γ θ).2
    rw [Prod.mk.eta] at e
    rw [e]
    exact mem_map.2 (univ_mem' fun x' => mem_range_self x')
  filter_upwards [(@Continuous.tendsto _ _ _ t γ hγ θ).eventually_mem hmem] with θ' h_theta_2
  obtain ⟨x', hx'⟩ := h_theta_2
  rw [← hx']
  simp [smul_eq_mul]

private lemma ode_uniqueness {G : Type} [Group G] (L : ℝ → ℝ → G) (F F' : ℝ → G)
    (hF : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F θ' = L θ θ' * F θ) (hF' : ∀ θ, ∀ᶠ θ' in 𝓝 θ, F' θ' = L θ θ' * F' θ)
    (h0 : F 0 = F' 0) (θ : ℝ) : F θ = F' θ := by
  have hs : IsClopen {θ | F θ = F' θ} := locally_constant_is_clopen fun θ => by
    filter_upwards [hF θ, hF' θ] with θ' h1 h2
    simp only [h1, h2, mul_left_cancel_iff]
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | F θ = F' θ} := by
    rw [h]
    exact mem_univ θ
  exact hθ

private lemma conjugate_in_stabilizer (hC : isomorphism_relation_axioms) (hE : local_trivialization_and_monodromy_condition) (Q : main_prop_structure k (d + 2)) (x : ℝ → good_function_structure_probabilistic_independence_bounds k (d + 2))
    (hx : Continuous x) (f : ℝ → MulAut (Order.involution_group (d + 2))) (hf : cocycle_condition_root_continuation_monodromy Q.R.K (fun θ => (x θ).valid_frame_to_embedding) f)
    (rational_in_zmultiples_implies_zero : f 0 = 1) (θ : ℝ) : perm_preserves_agreement_sets (f θ) (Q.ε (x 0)) (Q.ε (x θ)) := by
  have hs : IsClopen {θ | perm_preserves_agreement_sets (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := locally_constant_is_clopen fun θ => by
    filter_upwards [hf θ, (hx.tendsto θ).eventually (epsilon_locally_related hE Q (x θ))] with θ' h1 h2
    show perm_preserves_agreement_sets (f θ') _ _ ↔ perm_preserves_agreement_sets (f θ) _ _
    rw [h1]
    constructor
    · intro h
      have h3 := perm_preserves_agreement_sets.trans' hC h (perm_preserves_agreement_sets.inv' hC h2)
      rwa [inv_mul_cancel_left] at h3
    · intro h
      exact perm_preserves_agreement_sets.trans' hC h h2
  have h0 : (0 : ℝ) ∈ {θ | perm_preserves_agreement_sets (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    show perm_preserves_agreement_sets (f 0) _ _
    rw [rational_in_zmultiples_implies_zero]
    exact adjacency_reflexive hC _
  have h := hs.eq_univ ⟨0, h0⟩
  have hθ : θ ∈ {θ | perm_preserves_agreement_sets (f θ) (Q.ε (x 0)) (Q.ε (x θ))} := by
    rw [h]
    exact mem_univ θ
  exact hθ

theorem main_opaque_proposition : prop_c_implication_chain_root_continuation_monodromy := by
  intro hP intro_hypothesis_7 hE k d Q u v
  have hC := hP.carry
  obtain ⟨P⟩ := hP.group d (Fin k) (Q.ε u) v (Q.edges u).1 (no_universal_edge_cover hP.apply_swaps_along_list hP.prop_chain_5 Q u v)
  have neighbor_clopen : IsClopen (neighbor_set_def Q u) := clopen_set_construction hC hE Q u
  obtain ⟨t, hcov, hn⟩ := intro_hypothesis_7 (good_function_structure_probabilistic_independence_bounds k (d + 2)) P.G P.G (cocycle_on_clopen_set Q u v P)
    (cocycle_continuity hC hE Q u v P)
  refine ⟨{
      G := P.G
      Z := good_function_structure_probabilistic_independence_bounds k (d + 2) × P.G
      top := t
      act := mul_action_prod_group _ _
      π := Prod.fst
      principal := neighborhood_from_kernel _ t hcov hn
      N := P.N
      residual := P.residual
      anti := P.anti
      free := P.free
      T := P.T
      universal_parametrization_main := P.act
      t₀ := P.pt (Q.ε u) 1
      c := P.c
      w_bounded_cocycle := P.w_bounded_cocycle
      int_matrix_to_rat_smul := P.int_matrix_to_rat_smul }, neighbor_set_def Q u, ⟨1, adjacency_reflexive hC _⟩, neighbor_clopen, ?_⟩
  intro x φ g hx hx0 hφ hg
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero, hf2⟩ := hφ
  obtain ⟨γ, h_continuous_2, h_gamma_prop, bounded_shift_2⟩ := hg
  have h_sub_eq : ∀ θ, x θ ∈ neighbor_set_def Q u := by
    have h := (neighbor_clopen.preimage hx).eq_univ ⟨0, hx0⟩
    intro θ
    have : θ ∈ x ⁻¹' neighbor_set_def Q u := h ▸ mem_univ θ
    exact this
  have h_apply_7 := conjugate_in_stabilizer hC hE Q x hx f hf rational_in_zmultiples_implies_zero
  have analyticity_hyp := P.f_is_additive (Q.ε (x 0)) hx0
  set E : ℝ → P.G := fun θ => P.κ (Q.ε (x 0)) (f θ) (Q.ε (x θ)) with h_etale_chart_3
  have cocycle_eventually : ∀ θ, ∀ᶠ θ' in 𝓝 θ, E θ' = cocycle_on_clopen_set Q u v P (x θ) (x θ') * E θ := by
    intro θ
    filter_upwards [hf θ, (hx.tendsto θ).eventually (epsilon_locally_related hE Q (x θ))] with θ' h1 h2
    simp only [E, cocycle_on_clopen_set, h_sub_eq θ, h_sub_eq θ', and_self, ite_true]
    rw [h1]
    exact (analyticity_hyp.1 (f θ) (Q.ε (x θ)) (h_apply_7 θ)).1 _ _ h2
  have h_cocycle_clopen : ∀ θ, ∀ᶠ θ' in 𝓝 θ, (γ θ').2 = cocycle_on_clopen_set Q u v P (x θ) (x θ') * (γ θ).2 := by
    intro θ
    filter_upwards [local_cocycle_identity _ t hn γ h_continuous_2 θ] with θ' h
    have e1 : (γ θ).1 = x θ := h_gamma_prop θ
    have e2 : (γ θ').1 = x θ' := h_gamma_prop θ'
    rwa [e1, e2] at h
  have h_e_eq_zero : E 0 = 1 := by
    simp only [E, rational_in_zmultiples_implies_zero]
    exact (analyticity_hyp.2.1 1 (adjacency_reflexive hC _)).2 fun _ _ => rfl
  have hFE : ∀ θ, (γ θ).2 = E θ * (γ 0).2 := fun θ =>
    ode_uniqueness (fun a b => cocycle_on_clopen_set Q u v P (x a) (x b)) (fun θ => (γ θ).2) (fun θ => E θ * (γ 0).2) h_cocycle_clopen
      (fun θ => (cocycle_eventually θ).mono fun θ' h => by rw [h, mul_assoc]) (by simp [h_e_eq_zero]) θ
  have h2 : γ (2 * Real.pi) = ((γ 0).1, (γ 0).2 * g⁻¹) := bounded_shift_2
  have hx2 : x (2 * Real.pi) = x 0 := by
    rw [← h_gamma_prop (2 * Real.pi), ← h_gamma_prop 0]
    show (γ (2 * Real.pi)).1 = (γ 0).1
    rw [h2]
  have hφc : perm_preserves_agreement_sets φ (Q.ε (x 0)) (Q.ε (x 0)) := by
    have := h_apply_7 (2 * Real.pi)
    rwa [hf2, hx2] at this
  have hg' : g = (γ 0).2⁻¹ * (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)))⁻¹ * (γ 0).2 := by
    have h := hFE (2 * Real.pi)
    rw [h2] at h
    simp only [E, hf2, hx2] at h
    rw [mul_inv_eq_iff_eq_mul] at h
    calc g = (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)) * (γ 0).2)⁻¹ * (P.κ (Q.ε (x 0)) φ (Q.ε (x 0)) * (γ 0).2 * g) := by
          group
      _ = _ := by rw [← h]; group
  refine ⟨?_, ?_⟩
  · rw [← (analyticity_hyp.2.1 φ hφc), hg']
    constructor
    · intro h
      have := congrArg (fun y => (γ 0).2 * y * (γ 0).2⁻¹) h
      simpa [mul_assoc] using this
    · intro h
      simp [h]
  · intro w n hw hφw
    refine ⟨(γ 0).2⁻¹ • P.pt (Q.ε (x 0)) (φ w), fun s => ?_⟩
    have h1 := (analyticity_hyp.1 φ (Q.ε (x 0)) hφc).2 w hw
    have h3 := analyticity_hyp.2.2 w hw n ((γ 0).2 • s)
    rw [Fintype.card_fin, ← hφw, ← h1] at h3
    have key : ∀ y, P.c s ((γ 0).2⁻¹ • y) = P.c ((γ 0).2 • s) y := fun y => by
      rw [← P.int_matrix_to_rat_smul (γ 0).2⁻¹ ((γ 0).2 • s) y, inv_smul_smul]
    show P.c s (g • _) = P.c s _ - n
    rw [← h1, key, h3, hg']
    simp only [mul_smul, smul_inv_smul, inv_smul_smul, key]
    ring

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
