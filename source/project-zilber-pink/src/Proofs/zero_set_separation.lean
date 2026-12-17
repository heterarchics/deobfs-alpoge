import Proofs.axiom_bundle_chains
import Proofs.cocycle_lie_ideal

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
theorem relation_at_zero {f : A → ℂ} (hf : f ∈ F.theta_specialization θ) {a b : A} (h : valid_params_probabilistic_independence_bounds (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  have : eval (θ b) P = s ^ k * eval (θ a) P := by rw [e]; exact poly_q.aeval_homogeneous_scaling_rank_dimension_growth hP (RingHom.id ℂ) s (θ a)
  simp [this, hs]
omit [Fintype κ] in
theorem v_subset_x {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.ring_like_structure_on_relation X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1
theorem F_equivalence_transfer {W : Set A} (h : F.ring_like_structure_on_relation X (F.theta_specialization θ) W) {a b : A} (ha : a ∈ X) (hb : b ∈ X) (p : valid_params_probabilistic_independence_bounds (θ a) (θ b)) :
    b ∈ W ↔ a ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  simp only [Set.mem_ofPred_eq, ha, hb, true_and]
  exact forall₂_congr fun f hf => relation_at_zero (hT hf) p
omit [Fintype κ] in
theorem frac_ring_poly_reflexive (x : κ → ℂ) : valid_params_probabilistic_independence_bounds x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
omit [Fintype κ] in
theorem separation_sufficient_condition {𝓕 : Set (A → ℂ)} {W : Set A} (s : W ⊆ X)
    (h : ∀ p ∈ X, p ∉ W → ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0) : F.ring_like_structure_on_relation X 𝓕 W :=
  ⟨{f ∈ 𝓕 | ∀ q ∈ W, f q = 0}, fun _ h => h.1, Set.ext fun p => ⟨fun m => ⟨s m, fun _ hf => hf.2 p m⟩, fun m =>
    by_contra fun n => let ⟨f, a, b, c⟩ := h p m.1 n; c (m.2 f ⟨a, b⟩)⟩⟩
omit [Fintype κ] in
theorem separation_elimination {𝓕 : Set (A → ℂ)} {W : Set A} (h : F.ring_like_structure_on_relation X 𝓕 W) {p : A} (hp : p ∈ X) (n : p ∉ W) :
    ∃ f ∈ 𝓕, (∀ q ∈ W, f q = 0) ∧ f p ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := h
  by_contra c
  exact n ⟨hp, fun f hf => by_contra fun z => c ⟨f, hT hf, fun q hq => hq.2 f hf, z⟩⟩
theorem lead_from_matrix (ne : ∀ p ∈ X, θ p ≠ 0) {p : A} (hp : p ∈ X) : F.ring_like_structure_on_relation X (F.theta_specialization θ) {q ∈ X | valid_params_probabilistic_independence_bounds (θ p) (θ q)} := by
  refine separation_sufficient_condition (fun _ h => h.1) fun q hq n => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne p hp)
  have : ∃ j, θ p i * θ q j - θ p j * θ q i ≠ 0 := by
    by_contra c
    push Not at c
    have e : θ q = (θ q i / θ p i) • θ p := funext fun j => by
      have h0 : θ p i ≠ 0 := hi
      rw [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination c j
    exact n ⟨hq, _, fun z => ne q hq (by rw [e, z, zero_smul]), e⟩
  obtain ⟨j, hj⟩ := this
  refine ⟨_, ⟨1, C (θ p i) * MvPolynomial.X j - C (θ p j) * MvPolynomial.X i,
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun _ => trivial, rfl⟩, ?_, by simpa using hj⟩
  rintro t ⟨-, s, -, e⟩
  simp [e]; ring
theorem separation_pullback_along_map {a : A → A} (m : ∀ p ∈ X, a p ∈ X) (ζ : κ → ℂ) (π : κ → κ)
    (h : ∀ p ∈ X, valid_params_probabilistic_independence_bounds (fun k => ζ k * θ p (π k)) (θ (a p))) {W : Set A} (c : F.ring_like_structure_on_relation X (F.theta_specialization θ) W) :
    F.ring_like_structure_on_relation X (F.theta_specialization θ) {p ∈ X | a p ∈ W} := by
  refine separation_sufficient_condition (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := separation_elimination c (m p hp) fun h => n ⟨hp, h⟩
  have e : ∀ q ∈ X, eval (θ (a q)) P = 0 ↔ eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = 0 := by
    intro q hq
    obtain ⟨s, hs, e⟩ := h q hq
    have e1 : eval (θ (a q)) P = s ^ k * eval (fun k => ζ k * θ q (π k)) P := by
      rw [e]; exact poly_q.aeval_homogeneous_scaling_rank_dimension_growth hP (RingHom.id ℂ) s _
    have e2 : eval (θ q) (eval₂ C (fun c => C (ζ c) * MvPolynomial.X (π c)) P) = eval (fun k => ζ k * θ q (π k)) P := by
      rw [eval₂_comp_left, eval, coe_eval₂Hom]
      congr 1
      · ext r; simp
      · funext c; simp
    simp [e1, e2, hs]
  exact ⟨_, ⟨1 * k, _, hP.eval₂ _ _ (fun r => isHomogeneous_C _ _) fun c => isHomogeneous_C_mul_X _ _,
    fun _ => trivial, rfl⟩, fun q hq => (e q hq.1).1 (z _ hq.2), fun h => nz ((e p hp).2 h)⟩
end

section
variable {A A' κ : Type} [Fintype κ] {X : Set A} (X' : Set A') (θ : A' → κ → ℂ) (σ : A → A')
def up (W : Set A) : Set A' := {T ∈ X' | ∃ p ∈ W, valid_params_probabilistic_independence_bounds (θ (σ p)) (θ T)}
variable {X' θ σ}
omit [Fintype κ] in
theorem teichmuller_downward (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.ring_like_structure_on_relation X' (F.theta_specialization θ) W') :
    F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) {p ∈ X | σ p ∈ W'} := by
  refine separation_sufficient_condition (fun _ h => h.1) fun p hp n => ?_
  obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := separation_elimination c (m p hp) fun h => n ⟨hp, h⟩
  exact ⟨_, ⟨k, P, hP, fun _ => trivial, rfl⟩, fun q hq => z _ hq.2, nz⟩
theorem mem_up_iff (m : ∀ p ∈ X, σ p ∈ X') {W : Set A} (c : F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) W) {p : A} (hp : p ∈ X) :
    σ p ∈ up X' θ σ W ↔ p ∈ W :=
  ⟨fun ⟨_, _, hq, h⟩ => (F_equivalence_transfer c (v_subset_x c hq) hp h).2 hq, fun h => ⟨m p hp, p, h, frac_ring_poly_reflexive _⟩⟩
theorem up_surjective_on_subset (m : ∀ p ∈ X, σ p ∈ X') {W' : Set A'} (c : F.ring_like_structure_on_relation X' (F.theta_specialization θ) W') (s : W' ⊆ up X' θ σ X) :
    up X' θ σ {p ∈ X | σ p ∈ W'} = W' :=
  Set.ext fun T => ⟨fun ⟨a, p, hp, h⟩ => (F_equivalence_transfer c (m p hp.1) a h).2 hp.2, fun h =>
    let ⟨a, p, hp, e⟩ := s h; ⟨a, p, ⟨hp, (F_equivalence_transfer c (m p hp) a e).1 h⟩, e⟩⟩
theorem separation_pushforward_via_up (discriminant_coeff : F.ring_like_structure_on_relation X' (F.theta_specialization θ) (up X' θ σ X)) {W : Set A}
    (c : F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) W) : F.ring_like_structure_on_relation X' (F.theta_specialization θ) (up X' θ σ W) := by
  refine separation_sufficient_condition (fun _ h => h.1) fun T hT n => ?_
  by_cases h : T ∈ up X' θ σ X
  · obtain ⟨-, p, hp, e⟩ := h
    obtain ⟨_, ⟨k, P, hP, -, rfl⟩, z, nz⟩ := separation_elimination c hp fun h => n ⟨hT, p, h, e⟩
    have m : (fun T => eval (θ T) P) ∈ F.theta_specialization θ := ⟨k, P, hP, fun _ => trivial, rfl⟩
    exact ⟨_, m, fun _ ⟨_, q, hq, e⟩ => (relation_at_zero m e).2 (z q hq), fun h => nz ((relation_at_zero m e).1 h)⟩
  · obtain ⟨f, hf, z, nz⟩ := separation_elimination discriminant_coeff hT h
    exact ⟨f, hf, fun q ⟨a, p, hp, e⟩ => z q ⟨a, p, v_subset_x c hp, e⟩, nz⟩

theorem fin (n1 : F.height_bound_implications) (shift_two : F.range_el_three_inr) (unit_shift_lemma : F.base_case_prop) (rational_units_to_U_map : F.group_action_dimension_transfer_irreducible_component_dimension_3) (tr : transfer_principle_theta_series_lie_algebra) {G : Type} [Group G] {a : G → A → A}
    {Γ : Subgroup G} {nullstellensatz_hyp : Set A' → Prop} {covering_set : Set (A → ℂ)} {ring_like_prop : Set A → Prop} {R : A → A → Prop} {N : ℕ}
    (no : F.filter_structure_irreducible_component_dimension_3 X' (F.theta_specialization θ)) (group_span_via_action : F.least_witness_exists X' (F.theta_specialization θ) nullstellensatz_hyp) (op : F.finite_witness_set X' (F.theta_specialization θ) nullstellensatz_hyp)
    (ne : ∀ T ∈ X', θ T ≠ 0) (m : ∀ p ∈ X, σ p ∈ X') (sY : nullstellensatz_hyp (up X' θ σ X))
    (imaginary_part_det : F.dim X' (F.theta_specialization θ) (up X' θ σ X) = N)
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
    small_leading_coefficient X covering_set ring_like_prop R N := by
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
  obtain ⟨h_filter_structure, h_least_witness, h_sigma, op₁⟩ := tr A A' X (F.theta_specialization fun p => θ (σ p))
    (fun S => F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) S ∧ nullstellensatz_hyp (up X' θ σ S)) X' _ nullstellensatz_hyp (up X' θ σ) no group_span_via_action ⟨variable_in_iterated_poly_has_degree_one _, sY⟩
    (fun W W₁ => by ext T; simp only [up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [up]) ⟨fun W c => ⟨separation_pushforward_via_up discriminant_coeff c, units_map_matrix W (v_subset_x c)⟩, fun W c W₁ c₁ e => by rw [← is_unit_det_of_is_unit W c, e, is_unit_det_of_is_unit W₁ c₁],
      fun W' c => ⟨_, teichmuller_downward m c.1, up_surjective_on_subset m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := teichmuller_downward m (no.union _ _ (separation_pushforward_via_up discriminant_coeff c) (separation_pushforward_via_up discriminant_coeff c₁))
      simp only [Set.mem_union, and_or_left, Set.ofPred_or] at this
      rwa [is_unit_det_of_is_unit W c, is_unit_det_of_is_unit W₁ c₁] at this)
    (by simpa using teichmuller_downward m no.empty) (fun _ => Iff.rfl)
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
  obtain ⟨h_rational_units_2, -, h_third_component_4, h_rational_units, h_last_cond_2⟩ := rational_units_to_U_map A G a Γ X _ covering_set
    (fun S => F.ring_like_structure_on_relation X (F.theta_specialization fun p => θ (σ p)) S ∧ nullstellensatz_hyp (up X' θ σ S)) ring_like_prop h_filter_structure ac drop_prefix_x exists_with_subfield_closure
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
        exact ⟨D, hD, by rw [e, hs D (dX D hD).1, ← property_B_monotone_in_R D (dX D hD).1, ← e', is_unit_det_of_is_unit S c]⟩⟩) h_least_witness
  have orthogonal_pair_l := h_last_cond_2 (op₁ fun V h _ => op V h)
  refine ⟨⟨fun p hp => ?_, fun W c => (hs W (v_subset_x c)).trans ((exists_with_subfield_closure W).1 c).2, h_rational_units.1, ?_, h_rational_units.2⟩, orthogonal_pair_l,
    shift_two A X covering_set ring_like_prop h_rational_units_2 h_rational_units orthogonal_pair_l⟩
  · have sp := Set.singleton_subset_iff.2 hp
    rw [hs _ sp]
    have c := lead_from_matrix (θ := fun p => θ (σ p)) (fun q h => ne _ (m q h)) hp
    refine ⟨(exists_with_subfield_closure _).2 ⟨?_, Set.Subset.antisymm ?_ (at_5 _ ?_)⟩, ⟨p, at_5 _ sp rfl⟩, fun Y Z cayley_transform_cayley_transform_exponential cast_vec_int_to_rat h => ?_⟩
    · convert ((n1 A X _ h_filter_structure).2.2.1 _ (drop_prefix_x _ c).1 (by rintro _ ⟨γ, x, rfl⟩; exact (drop_prefix_x _ c).2 γ x)).1 using 1
      rw [← property_B_monotone_in_R _ sp]
      ext q
      constructor
      · rintro ⟨γ, x, t, ⟨y, -, _, rfl, z⟩, e⟩
        exact ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e.symm⟩
      · rintro ⟨_, ⟨γ, x, rfl⟩, t, ⟨y, z⟩, e⟩
        exact ⟨γ, x, t, ⟨y, m t y, p, rfl, z⟩, e.symm⟩
    · rintro _ ⟨γ, x, _, ⟨δ, y, _, rfl, rfl⟩, rfl⟩
      exact ⟨γ * δ, Γ.mul_mem x y, _, rfl, (((ac _ hp).2 δ y).2 γ x).symm⟩
    · rintro _ ⟨γ, x, _, rfl, rfl⟩; exact am γ x _ hp
    · have k : ∀ Y, F.ring_like_structure_on_relation X covering_set Y → p ∈ Y → F.theta_image_set a Γ {p} ⊆ Y := fun Y c h q ⟨γ, x, t, y, e⟩ =>
        ((exists_with_subfield_closure Y).1 c).2.subset ⟨γ, x, t, y ▸ h, e⟩
      exact (h (at_5 _ sp rfl)).imp (k Y cayley_transform_cayley_transform_exponential) (k Z cast_vec_int_to_rat)
  · have := ((n1 A' X' _ no).2.2.2.2 _ (group_span_via_action.1 _ sY)).1
    rw [imaginary_part_det, ← h_sigma, ← h_third_component_4] at this
    exact this
end

end theta_series_lie_algebra.siegel_parabolic_covering
