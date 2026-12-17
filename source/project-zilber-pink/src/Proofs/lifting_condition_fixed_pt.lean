import Proofs.zero_set_separation
import Proofs.admissible_map_filter_dim
import Proofs.orbit_closure_finite_action

set_option autoImplicit false
noncomputable section
namespace good_triples_height.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial theta_series_lie_algebra theta_series_lie_algebra.siegel_parabolic_covering
variable {A A' κ : Type} [Fintype κ] {X : Set A} {X' : Set A'} {θ : A' → κ → ℂ} {σ : A → A'}

section
variable {𝓕 : Set (A → ℂ)} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'} (h : K.admissible_map_filter.lie_submodule_congruence_data X 𝓕 X' 𝓕' φ) {nullstellensatz_hyp : Set A' → Prop}
include h
theorem least_fixed_point_preservation {W S : Set A} (W_divisibility_four : F.ring_like_structure_on_relation X 𝓕 W) (cS : F.ring_like_structure_on_relation X 𝓕 S)
    (l : IsLeast {S' | nullstellensatz_hyp S' ∧ φ W ⊆ S'} (φ S)) : IsLeast {S | (F.ring_like_structure_on_relation X 𝓕 S ∧ nullstellensatz_hyp (φ S)) ∧ W ⊆ S} S :=
  ⟨⟨⟨cS, l.1.1⟩, K.admissible_map_filter.identity_2 h W_divisibility_four cS l.1.2⟩, fun _ x => K.admissible_map_filter.identity_2 h cS x.1.1 (l.2 ⟨x.1.2, K.admissible_map_filter.mono h x.2⟩)⟩
theorem order_isomorphism_preserves_least (no : F.filter_structure_irreducible_component_dimension_3 X' 𝓕') (group_span_via_action : F.least_witness_exists X' 𝓕' nullstellensatz_hyp) (h_filter_structure : F.filter_structure_irreducible_component_dimension_3 X 𝓕)
    (h_least_witness : F.least_witness_exists X 𝓕 fun S => F.ring_like_structure_on_relation X 𝓕 S ∧ nullstellensatz_hyp (φ S)) (sY : nullstellensatz_hyp (φ X)) {V W : Set A} (base_exp_two_b_pow_b : F.ring_like_structure_on_relation X 𝓕 V)
    (o : F.is_maximal_irreducible_in X 𝓕 (fun S => F.ring_like_structure_on_relation X 𝓕 S ∧ nullstellensatz_hyp (φ S)) V W) : F.is_maximal_irreducible_in X' 𝓕' nullstellensatz_hyp (φ V) (φ W) := by
  have relation_monotone_zero_level : ∀ W, F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W →
      F.codimension_irreducible_component_dimension_3 X' 𝓕' nullstellensatz_hyp (φ W) = F.codimension_irreducible_component_dimension_3 X 𝓕 (fun S => F.ring_like_structure_on_relation X 𝓕 S ∧ nullstellensatz_hyp (φ S)) W := fun W s => by
    obtain ⟨S', l⟩ := group_span_via_action.2 _ ((K.admissible_map_filter.admissible_map_preserves_compactness h s.1).1 s)
    obtain ⟨S, c, rfl⟩ := K.admissible_map_filter.exists_tau_matching_JQ h (group_span_via_action.1 _ l.1.1).1 (l.2 ⟨sY, (K.admissible_map_filter.g_S_bound h s.1).2⟩)
    unfold F.codimension_irreducible_component_dimension_3
    rw [K.admissible_map_filter.sInf_dim_equals_least_dim no.bdd group_span_via_action.1 l, K.admissible_map_filter.sInf_dim_equals_least_dim h_filter_structure.bdd h_least_witness.1 (least_fixed_point_preservation h s.1 c l), K.admissible_map_filter.dim_eq_under_morphism h c,
      K.admissible_map_filter.dim_eq_under_morphism h s.1]
  refine ⟨(K.admissible_map_filter.admissible_map_preserves_compactness h o.1.1).1 o.1, K.admissible_map_filter.mono h o.2.1, fun W' x y z => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := K.admissible_map_filter.exists_tau_matching_JQ h x.1 (z.trans (K.admissible_map_filter.g_S_bound h base_exp_two_b_pow_b).2)
  have s := (K.admissible_map_filter.admissible_map_preserves_compactness h c).2 x
  rw [relation_monotone_zero_level W o.1, relation_monotone_zero_level W₁ s]
  exact o.2.2 W₁ s ((K.admissible_map_filter.admissible_map_strict_subset_iff h o.1.1 c).2 y) (K.admissible_map_filter.identity_2 h c base_exp_two_b_pow_b z)
end

def lifting_condition_growth_bounds_and_lifting (X : Set A) (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A') (nullstellensatz_hyp : Set A' → Prop) (covering_set : Set (A → ℂ))
    (ring_like_prop : Set A → Prop) (R : A → A → Prop) (𝒟 : Set (Set A)) : Prop := ∀ V, F.ring_like_structure_on_relation X covering_set V →
  F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) V ∧ ∀ W₀, F.is_maximal_irreducible_in X covering_set ring_like_prop V W₀ →
    (∃ W', F.is_maximal_irreducible_in X' (F.theta_specialization θ) nullstellensatz_hyp (up X' θ σ V) W' ∧ W₀ = relation_image_theta_series_lie_algebra R {p ∈ X | σ p ∈ W'} ∧ ∀ D ∈ 𝒟,
      IsLeast {S | nullstellensatz_hyp S ∧ W' ⊆ S} (up X' θ σ D) → IsLeast {S | ring_like_prop S ∧ W₀ ⊆ S} (relation_image_theta_series_lie_algebra R D)) ∧
    ∀ p ∈ W₀, ∃ W', F.is_maximal_irreducible_in X' (F.theta_specialization θ) nullstellensatz_hyp (up X' θ σ V) W' ∧ σ p ∈ W' ∧ F.dim X' (F.theta_specialization θ) W' = F.dim X covering_set W₀

theorem lifting_condition_main (n1 : F.height_bound_implications) (unit_shift_lemma : F.base_case_prop) (tr : transfer_principle_theta_series_lie_algebra) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {nullstellensatz_hyp : Set A' → Prop} {covering_set : Set (A → ℂ)} {ring_like_prop : Set A → Prop} {R : A → A → Prop}
    (no : F.filter_structure_irreducible_component_dimension_3 X' (F.theta_specialization θ)) (group_span_via_action : F.least_witness_exists X' (F.theta_specialization θ) nullstellensatz_hyp)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : nullstellensatz_hyp (up X' θ σ X))
    (ac : ∀ p ∈ X, a 1 p = p ∧ ∀ γ ∈ Γ, a γ p ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) p = a δ (a γ p))
    (hR : ∀ p ∈ X, ∀ q, R p q ↔ ∃ γ ∈ Γ, q = a γ p)
    (mv : ∀ γ ∈ Γ, ∀ W, F.ring_like_structure_on_relation X' (F.theta_specialization θ) W → F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) {p ∈ X | σ (a γ p) ∈ W})
    (proper_subgroup_existence : ∃ G₀ : Set G, G₀.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G₀, γ' ∈ Γ ∧ ∀ p ∈ X, valid_params_probabilistic_independence_bounds (θ (σ p)) (θ (σ (a (γ'⁻¹ * γ) p))))
    (sep : ∀ p ∈ X, ∀ q ∈ X, valid_params_probabilistic_independence_bounds (θ (σ p)) (θ (σ q)) → ∃ γ ∈ Γ, q = a γ p)
    (f1 : ∀ f ∈ covering_set, F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) {p ∈ X | f p = 0} ∧
      ∀ γ ∈ Γ, ∀ p ∈ X, f p = 0 → f (a γ p) = 0)
    (f2 : ∀ h ∈ F.theta_specialization θ, ∃ f ∈ covering_set, ∀ p ∈ X, f p = 0 ↔ ∃ γ ∈ Γ, h (σ (a γ p)) = 0)
    (𝒟 : Set (Set A)) (dX : ∀ D ∈ 𝒟, D ⊆ X ∧ ∀ γ ∈ Γ, a γ '' D ∈ 𝒟)
    (s0 : ∀ S, ring_like_prop S ↔ ∃ D ∈ 𝒟, S = relation_image_theta_series_lie_algebra R D)
    (s1 : ∀ S' ⊆ up X' θ σ X, nullstellensatz_hyp S' ↔ ∃ D ∈ 𝒟, S' = up X' θ σ D) :
    lifting_condition_growth_bounds_and_lifting X X' θ σ nullstellensatz_hyp covering_set ring_like_prop R 𝒟 := by
  classical
  have nm : ∀ γ ∈ Γ, ∀ p ∈ X, ∀ q ∈ X, valid_params_probabilistic_independence_bounds (θ (σ p)) (θ (σ q)) → valid_params_probabilistic_independence_bounds (θ (σ (a γ p))) (θ (σ (a γ q))) :=
    fun γ hγ p hp q hq e => by
      have u := m _ ((ac p hp).2 γ hγ).1
      exact ((F_equivalence_transfer (mv γ hγ _ (lead_from_matrix ne u)) hp hq e).2 ⟨hp, u, frac_ring_poly_reflexive _⟩).2.2
  have discriminant_coeff := (group_span_via_action.1 _ sY).1
  have variable_in_iterated_poly_has_degree_one : ∀ 𝓕 : Set (A → ℂ), F.ring_like_structure_on_relation X 𝓕 X := fun _ => ⟨∅, by simp, by simp⟩
  have is_unit_det_of_is_unit : ∀ W, F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) W → {p ∈ X | σ p ∈ up X' θ σ W} = W := fun W c =>
    Set.ext fun p => ⟨fun h => (mem_up_iff m c h.1).1 h.2, fun h => ⟨v_subset_x c h, (mem_up_iff m c (v_subset_x c h)).2 h⟩⟩
  have units_map_matrix : ∀ W ⊆ X, up X' θ σ W ⊆ up X' θ σ X := fun W s T ⟨a, p, hp, e⟩ => ⟨a, p, s hp, e⟩
  have hy : K.admissible_map_filter.lie_submodule_congruence_data X (F.theta_specialization fun p => θ (σ p)) X' (F.theta_specialization θ) (up X' θ σ) := K.admissible_map_filter.lie_submodule_congruence_data.mk
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨separation_pushforward_via_up discriminant_coeff c, units_map_matrix W (v_subset_x c)⟩, fun W c W₁ c₁ e => by rw [← is_unit_det_of_is_unit W c, e, is_unit_det_of_is_unit W₁ c₁],
      fun W' c => ⟨_, teichmuller_downward m c.1, up_surjective_on_subset m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := teichmuller_downward m (no.union _ _ (separation_pushforward_via_up discriminant_coeff c) (separation_pushforward_via_up discriminant_coeff c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [is_unit_det_of_is_unit W c, is_unit_det_of_is_unit W₁ c₁] at this)
    (by simpa using teichmuller_downward m no.empty) (variable_in_iterated_poly_has_degree_one _)
  obtain ⟨h_filter_structure, h_least_witness, -, -⟩ := tr A A' X (F.theta_specialization fun p => θ (σ p))
    (fun S => F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) S ∧ nullstellensatz_hyp (up X' θ σ S)) X' _ nullstellensatz_hyp (up X' θ σ) no group_span_via_action ⟨variable_in_iterated_poly_has_degree_one _, sY⟩
    hy.U hy.e hy.B hy.Uc hy.c0 fun _ => Iff.rfl
  have inv_apply_2 : ∀ γ ∈ Γ, ∀ p ∈ X, a γ⁻¹ (a γ p) = p ∧ a γ (a γ⁻¹ p) = p := fun γ hγ p hp =>
    ⟨by rw [← ((ac p hp).2 γ hγ).2 _ (Γ.inv_mem hγ), inv_mul_cancel, (ac p hp).1],
      by rw [← ((ac p hp).2 _ (Γ.inv_mem hγ)).2 _ hγ, mul_inv_cancel, (ac p hp).1]⟩
  have am : ∀ γ ∈ Γ, ∀ p ∈ X, a γ p ∈ X := fun γ hγ p hp => ((ac p hp).2 γ hγ).1
  have hs : ∀ W ⊆ X, relation_image_theta_series_lie_algebra R W = F.theta_image_set a Γ W := fun W s => Set.ext fun q =>
    ⟨fun ⟨p, hp, h⟩ => let ⟨γ, x, y⟩ := (hR p (s hp) q).1 h; ⟨γ, x, p, hp, y⟩,
      fun ⟨γ, x, p, hp, y⟩ => ⟨p, hp, (hR p (s hp) q).2 ⟨γ, x, y⟩⟩⟩
  have at_5 : ∀ W ⊆ X, W ⊆ F.theta_image_set a Γ W := fun W s p hp => ⟨1, Γ.one_mem, p, hp, (ac p (s hp)).1.symm⟩
  obtain ⟨G₀, constraint_function, proper_subgroup_existence⟩ := proper_subgroup_existence
  have drop_prefix_x : ∀ W, F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧
      ∀ γ ∈ Γ, F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) (a γ '' W) := fun W c => by
    refine ⟨(constraint_function.image fun γ => a γ '' W).subset ?_, fun γ hγ => ?_⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨γ', x, y, z⟩ := proper_subgroup_existence γ hγ
      have he := Γ.mul_mem (Γ.inv_mem y) hγ
      have k : ∀ p ∈ X, a γ' (a (γ'⁻¹ * γ) p) = a γ p := fun p hp => by
        rw [← ((ac p hp).2 _ he).2 _ y, mul_inv_cancel_left]
      refine ⟨γ', x, Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have u := am _ (Γ.inv_mem he) p (v_subset_x c hp)
        have v := (inv_apply_2 _ he p (v_subset_x c hp)).2
        exact ⟨_, (F_equivalence_transfer c u (am _ he _ u) (z _ u)).1 (by rwa [v]), by rw [← k _ u, v]⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, (F_equivalence_transfer c (v_subset_x c hp) (am _ he _ (v_subset_x c hp)) (z _ (v_subset_x c hp))).2 hp, k p (v_subset_x c hp)⟩
    · convert mv _ (Γ.inv_mem hγ) _ (separation_pushforward_via_up discriminant_coeff c) using 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨am γ hγ q (v_subset_x c hq), by rw [(inv_apply_2 γ hγ q (v_subset_x c hq)).1]; exact (mem_up_iff m c (v_subset_x c hq)).2 hq⟩
      · exact fun h => ⟨_, (mem_up_iff m c (am _ (Γ.inv_mem hγ) p h.1)).1 h.2, (inv_apply_2 γ hγ p h.1).2⟩
  have exists_with_subfield_closure : ∀ W, F.ring_like_structure_on_relation X covering_set W ↔ F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) W ∧ F.theta_image_set a Γ W = W := fun W => by
    constructor
    · intro c
      refine ⟨separation_sufficient_condition (v_subset_x c) fun p hp n => ?_, Set.Subset.antisymm ?_ (at_5 W (v_subset_x c))⟩
      · obtain ⟨f, hf, z, nz⟩ := separation_elimination c hp n
        obtain ⟨h, x, y, w⟩ := separation_elimination (f1 f hf).1 hp fun h => nz h.2
        exact ⟨h, x, fun q hq => y q ⟨v_subset_x c hq, z q hq⟩, w⟩
      · obtain ⟨T, hT, rfl⟩ := c
        rintro _ ⟨γ, hγ, p, hp, rfl⟩
        exact ⟨am γ hγ p hp.1, fun f hf => (f1 f (hT hf)).2 γ hγ p hp.1 (hp.2 f hf)⟩
    · rintro ⟨c, st⟩
      refine separation_sufficient_condition (v_subset_x c) fun p hp n => ?_
      obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := ((unit_shift_lemma A κ X _).1 W c).2.2
        (((constraint_function.inter_of_left Γ).image fun γ => a γ⁻¹ p).toFinset) (by
          simp only [Set.Finite.mem_toFinset]
          rintro _ ⟨γ, hγ, rfl⟩
          exact ⟨am _ (Γ.inv_mem hγ.2) p hp, fun h => n (st.subset ⟨γ, hγ.2, _, h, (inv_apply_2 γ hγ.2 p hp).2.symm⟩)⟩)
      have mm : (fun T => eval (θ T) P) ∈ F.theta_specialization θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
      obtain ⟨f, hf, e⟩ := f2 _ mm
      refine ⟨f, hf, fun q hq => (e q (v_subset_x c hq)).2 ⟨1, Γ.one_mem, by rw [(ac q (v_subset_x c hq)).1]; exact z q hq⟩,
        fun h => ?_⟩
      obtain ⟨γ, hγ, h⟩ := (e p hp).1 h
      obtain ⟨γ', x, y, w⟩ := proper_subgroup_existence _ (Γ.inv_mem hγ)
      have := (relation_at_zero mm (w _ (am γ hγ p hp))).2 h
      rw [← ((ac p hp).2 γ hγ).2 _ (Γ.mul_mem (Γ.inv_mem y) (Γ.inv_mem hγ)), inv_mul_cancel_right] at this
      exact nz _ ((Set.Finite.mem_toFinset _).2 ⟨γ', ⟨x, y⟩, rfl⟩) this
  have property_B_monotone_in_R : ∀ D ⊆ X, F.theta_image_set a Γ {p ∈ X | σ p ∈ up X' θ σ D} = F.theta_image_set a Γ D := fun D s => by
    refine Set.Subset.antisymm ?_ fun q ⟨γ, x, p, hp, e⟩ => ⟨γ, x, p, ⟨s hp, m p (s hp), p, hp, frac_ring_poly_reflexive _⟩, e⟩
    rintro _ ⟨γ, hγ, q, ⟨hq, -, p, hp, e⟩, rfl⟩
    obtain ⟨δ, hδ, rfl⟩ := sep p (s hp) q hq e
    exact ⟨γ * δ, Γ.mul_mem hγ hδ, p, hp, (((ac p (s hp)).2 δ hδ).2 γ hγ).symm⟩
  intro V base_exp_two_b_pow_b
  refine ⟨((exists_with_subfield_closure V).1 base_exp_two_b_pow_b).1, fun W₀ o => ?_⟩
  obtain ⟨⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩, W_Ex_zero_if_EE_eigen⟩ := approximation_growth_bounds.orbit_closure_filter.orbit_quotient_minimal_set_correspondence
    (is_toric_image_set := fun S => F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) S ∧ nullstellensatz_hyp (up X' θ σ S)) (nullstellensatz_hyp := ring_like_prop) exists_with_subfield_closure n1 h_filter_structure ac drop_prefix_x
    (fun S ⟨c, s⟩ γ hγ => by
      obtain ⟨D, hD, e⟩ := (s1 _ (units_map_matrix S (v_subset_x c))).1 s
      have c' := (drop_prefix_x S c).2 γ hγ
      refine ⟨c', (s1 _ (units_map_matrix _ (v_subset_x c'))).2 ⟨_, (dX D hD).2 γ hγ, Set.Subset.antisymm ?_ ?_⟩⟩
      · rintro T ⟨x, _, ⟨q, hq, rfl⟩, t, ht, y⟩
        obtain ⟨-, p, hp, z⟩ := e.subset ((mem_up_iff m c (v_subset_x c hq)).2 hq)
        obtain ⟨u, hu, w⟩ := nm γ hγ p ((dX D hD).1 hp) q (v_subset_x c hq) z
        exact ⟨x, _, ⟨p, hp, rfl⟩, t * u, mul_ne_zero ht hu, by rw [y, w, mul_smul]⟩
      · rintro T ⟨x, _, ⟨p, hp, rfl⟩, y⟩
        have u := (dX D hD).1 hp
        exact ⟨x, _, ⟨p, (mem_up_iff m c u).1 (e.symm.subset ⟨m p u, p, hp, frac_ring_poly_reflexive _⟩), rfl⟩, y⟩)
    (fun S' => (s0 S').trans ⟨fun ⟨D, hD, e⟩ => by
        have s := (s1 _ (units_map_matrix D (dX D hD).1)).2 ⟨D, hD, rfl⟩
        refine ⟨_, ⟨teichmuller_downward m (group_span_via_action.1 _ s).1, by rwa [up_surjective_on_subset m (group_span_via_action.1 _ s).1 (units_map_matrix D (dX D hD).1)]⟩, ?_⟩
        rw [e, hs D (dX D hD).1, property_B_monotone_in_R D (dX D hD).1],
      fun ⟨S, ⟨c, s⟩, e⟩ => by
        obtain ⟨D, hD, e'⟩ := (s1 _ (units_map_matrix S (v_subset_x c))).1 s
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← property_B_monotone_in_R D (dX D hD).1, ← e', is_unit_det_of_is_unit S c]⟩⟩) h_least_witness base_exp_two_b_pow_b o
  have tr := fun W => order_isomorphism_preserves_least hy no group_span_via_action h_filter_structure h_least_witness sY ((exists_with_subfield_closure V).1 base_exp_two_b_pow_b).1 (W := W)
  refine ⟨⟨_, tr W w_of_EE_identity, by rw [is_unit_det_of_is_unit W w_of_EE_identity.1.1, hs W (v_subset_x w_of_EE_identity.1.1), w_of_WEx_identity], fun D hD h => ?_⟩, fun p hp => ?_⟩
  · have c := (group_span_via_action.1 _ h.1.1).1
    have e := up_surjective_on_subset m c (units_map_matrix D (dX D hD).1)
    rw [hs D (dX D hD).1, ← property_B_monotone_in_R D (dX D hD).1]
    exact W_cubed_zero _ (least_fixed_point_preservation hy w_of_EE_identity.1.1 (teichmuller_downward m c) (by rwa [e]))
  · obtain ⟨W, x, y, z⟩ := W_Ex_zero_if_EE_eigen p hp
    exact ⟨_, tr W x, (mem_up_iff m x.1.1 (v_subset_x x.1.1 y)).2 y, (K.admissible_map_filter.dim_eq_under_morphism hy x.1.1).symm.trans z⟩
end good_triples_height.siegel_parabolic_covering
