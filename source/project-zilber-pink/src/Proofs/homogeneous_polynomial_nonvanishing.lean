import Proofs.subvariety_filtration
import Proofs.group_action_lie_algebra
import Proofs.alg_closure_countability

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U.degree_growth_transfer
open matrix_quadratic_form_bounds Matrix MvPolynomial group_action_lie_algebra
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j M : ℕ}

theorem scaling {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hm]
  ring

theorem aeval_on_eigenvector {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _

theorem v_subset_x {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.ring_like_structure_on_relation X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1

theorem dim_bound_for_special_set (f : symplectic_structure) (lv : OpSubgroupStructure g M) {W : Set (triplet_structure g)} (hW : Sub M W) {K : Set ℂ} {w : ℕ} {ω : ℝ}
    (h : sparse_generator_exists K M w ω W) : good_dim M W ≤ w := by
  have product_height := f.exists_reduction g M _ lv.1
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (product_height.ne τ (v_subset_x hW.1 hτ))
  have e : good_dim M W = _ := (f.dimension_equals_height _ _ _ _ _ product_height).2 W c₀ hW ⟨τ, hτ, h0⟩
  by_contra k
  obtain ⟨i, hi⟩ := ((f.smoothness_lifted_2 _ _ (((f.clifford_identities _ _ _ _ _ product_height).2 c₀).1 W hW ⟨τ, hτ, h0⟩).1).1 (w + 1)).1 (by omega)
  obtain ⟨-, P, -, P0, ⟨⟨n, -, hn⟩, -⟩, z⟩ := h (Fin.cons c₀ i)
  have ev : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun a => x a.succ / x 0)
      (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ n * eval x P := fun x x0 => by
    rw [aeval_on_eigenvector, ← scaling hn]
    congr 2
    funext a
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [x0]
    · simp [div_eq_inv_mul]
  have Q_nonneg_diagonal := hi (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (by
    rw [F.affine_substitution, mem_vanishingIdeal_iff]
    rintro _ ⟨σ, ⟨a, b⟩, rfl⟩
    rw [aeval_eq_eval, eval_rename]
    exact (ev (rational_theta_series M σ ∘ Fin.cons c₀ i) b).trans (by rw [z σ a, mul_zero]))
  refine mul_ne_zero (X_ne_zero (0 : Fin (w + 2))) P0 (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
  intro x0
  have := ev x x0
  rw [Q_nonneg_diagonal, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero x0))

theorem rename_preserves_coeff_property {σ τ : Type} (c : σ → τ) {P : MvPolynomial σ ℂ} (h : ∀ m, P.coeff m ∈ has_rational_scaling) (m) :
    (rename c P).coeff m ∈ has_rational_scaling := by
  choose q hq using h
  have : P = MvPolynomial.map (Rat.castHom ℂ) (∑ m ∈ P.support, monomial m (q m)) := by simp [map_monomial, hq]
  rw [this, ← map_rename, coeff_map]
  exact ⟨_, rfl⟩

theorem product_update_split {α : Type} {V : Set α} {τ : Fin j → α} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : α} (hx : x ∈ V) (l : Fin j) :
    Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]

theorem rescaled_function (fromBlocks_2 : product_structure_property) {P : MvPolynomial (separating_model_data (j * g) M) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {τ : Fin j → triplet_structure g}
    (h : ∀ i, τ i ∈ symm_implies g) (i : Fin j) : ∃ Q : MvPolynomial (separating_model_data g M) ℂ, Q.IsHomogeneous k ∧
      ∀ x ∈ symm_implies g, eval (rational_theta_series M x) Q = eval (rational_theta_series M (reindex_family_via_equiv_structure_transfer_via_reindexing (Function.update τ i x))) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, rational_theta_series M (τ l) (c ∘ Sum.map (fiber_set_bounded_dependence_structure l) (fiber_set_bounded_dependence_structure l))) *
    X (c ∘ Sum.map (fiber_set_bounded_dependence_structure i) (fiber_set_bounded_dependence_structure i))) P, by
      simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x hx => ?_⟩
  rw [aeval_on_eigenvector]
  congr 2
  funext c
  rw [((fromBlocks_2 g j).1 _ (product_update_split h i hx)).2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul,
    eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])

theorem both {V : Set (triplet_structure g)} (hV : Sub M V) {P Q : MvPolynomial (separating_model_data g M) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k)
    (hQ : Q.IsHomogeneous l) {a b : triplet_structure g} (ha : a ∈ V) (hb : b ∈ V) (pa : eval (rational_theta_series M a) P ≠ 0)
    (countable_alg_closed : eval (rational_theta_series M b) Q ≠ 0) : ∃ x ∈ V, eval (rational_theta_series M x) P ≠ 0 ∧ eval (rational_theta_series M x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial (separating_model_data g M) ℂ} {k : ℕ}, P.IsHomogeneous k →
      ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) {τ ∈ symm_implies g | eval (rational_theta_series M τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (rational_theta_series M τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (rational_theta_series M x) P = 0
    · exact Or.inl ⟨v_subset_x hV.1 hx, e⟩
    · exact Or.inr ⟨v_subset_x hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, countable_alg_closed (h hb).2]

def nonvanishing_on_set_homogeneous_polynomial_nonvanishing (V : Set (triplet_structure g)) (P : MvPolynomial (separating_model_data (j * g) M) ℂ) : Prop :=
  ∃ τ : Fin j → triplet_structure g, (∀ i, τ i ∈ V) ∧ eval (rational_theta_series M (reindex_family_via_equiv_structure_transfer_via_reindexing τ)) P ≠ 0

theorem nonvanishing_on_set_homogeneous_polynomial_nonvanishing.mul (fromBlocks_2 : product_structure_property) {V : Set (triplet_structure g)} (hV : Sub M V) {P Q : MvPolynomial (separating_model_data (j * g) M) ℂ} {k l : ℕ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : nonvanishing_on_set_homogeneous_polynomial_nonvanishing V P) (q : nonvanishing_on_set_homogeneous_polynomial_nonvanishing V Q) : nonvanishing_on_set_homogeneous_polynomial_nonvanishing V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → triplet_structure g, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (rational_theta_series M (reindex_family_via_equiv_structure_transfer_via_reindexing a)) P ≠ 0 ∧ eval (rational_theta_series M (reindex_family_via_equiv_structure_transfer_via_reindexing b)) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := q
      exact ⟨a, b, a1, bound_iterated, a2, k_leq_R_bound, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, bound_iterated, a2, k_leq_R_bound, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := rescaled_function fromBlocks_2 hP (fun i => v_subset_x hV.1 (a1 i)) i
      obtain ⟨Q', q_bracket_bound, pm_identity⟩ := rescaled_function fromBlocks_2 hQ (fun i => v_subset_x hV.1 (bound_iterated i)) i
      obtain ⟨x, hx, x1, c0_prime_bound⟩ := both hV p1 q_bracket_bound (a1 i) (bound_iterated i)
        (by rwa [p2 _ (v_subset_x hV.1 (a1 i)), Function.update_eq_self])
        (by rwa [pm_identity _ (v_subset_x hV.1 (bound_iterated i)), Function.update_eq_self])
      refine ⟨_, _, product_update_split a1 i hx, product_update_split bound_iterated i hx, p2 x (v_subset_x hV.1 hx) ▸ x1, pm_identity x (v_subset_x hV.1 hx) ▸ c0_prime_bound, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, k_leq_R_bound, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 k_leq_R_bound⟩

theorem existence_vanishing_polynomial_homogeneous_polynomial_nonvanishing (fromBlocks_2 : product_structure_property) {V : Set (triplet_structure g)} (hV : Sub M V) (D : ℕ) (t : Finset (Set (triplet_structure (j * g))))
    (h : ∀ W ∈ t, ∃ P, complex_structure_matrix Set.univ D P ∧ nonvanishing_on_set_homogeneous_polynomial_nonvanishing V P ∧ ∀ T ∈ W, eval (rational_theta_series M T) P = 0) :
    ∃ (Θ : MvPolynomial (separating_model_data (j * g) M) ℂ) (k : ℕ), k ≤ t.card * D ∧ Θ.IsHomogeneous k ∧ nonvanishing_on_set_homogeneous_polynomial_nonvanishing V Θ ∧
      ∀ W ∈ t, ∀ T ∈ W, eval (rational_theta_series M T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, bound_iterated, k_leq_R_bound⟩, -⟩, card_le_two_pow_T, block_matrix_assembly⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul k_leq_R_bound,
      a3.mul fromBlocks_2 hV a2 k_leq_R_bound card_le_two_pow_T, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [block_matrix_assembly T hT, mul_zero]
    · rw [a_le_t_minus_invR_times_J_with_Q W' m T hT, zero_mul]

theorem dimension_bound_from_vanishing (fromBlocks_2 : product_structure_property) {V : Set (triplet_structure g)} (hV : Sub M V) {Θ : MvPolynomial (separating_model_data (j * g) M) ℂ} {k D : ℕ} (hk : k ≤ D)
    (hΘ : Θ.IsHomogeneous k) (nz : nonvanishing_on_set_homogeneous_polynomial_nonvanishing V Θ) (z : ∀ W : Fin j → Set (triplet_structure g), (∀ i, Sub M (W i) ∧ W i ⊆ V ∧
      relation_monotone_zero_level M (W i) < relation_monotone_zero_level M V) → ∀ τ : Fin j → triplet_structure g, (∀ i, τ i ∈ W i) → eval (rational_theta_series M (reindex_family_via_equiv_structure_transfer_via_reindexing τ)) Θ = 0) : nonvanishing_polynomial_condition_subvariety_transcendence_framework M D V := by
  by_contra hn
  have key : ∀ s : Finset (Fin j), ∃ a : Fin j → triplet_structure g, (∀ i, a i ∈ V) ∧ eval (rational_theta_series M (reindex_family_via_equiv_structure_transfer_via_reindexing a)) Θ ≠ 0 ∧
      ∀ i ∈ s, ∃ W, (Sub M W ∧ W ⊆ V ∧ relation_monotone_zero_level M W < relation_monotone_zero_level M V) ∧ a i ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := nz
      exact ⟨a, a1, a2, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, q_bracket_bound, pm_identity⟩ := rescaled_function fromBlocks_2 hΘ (fun i => v_subset_x hV.1 (a1 i)) i
      by_contra hc
      refine hn ⟨Q, ⟨⟨k, hk, q_bracket_bound⟩, fun _ => trivial⟩, ⟨a i, a1 i, by
        rwa [pm_identity _ (v_subset_x hV.1 (a1 i)), Function.update_eq_self]⟩, fun W w_of_EE_identity w_of_WEx_identity W_cubed_zero x hx => by_contra fun x0 =>
          hc ⟨_, product_update_split a1 i (w_of_WEx_identity hx), pm_identity x (v_subset_x hV.1 (w_of_WEx_identity hx)) ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [⟨W, ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩, hx⟩, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  choose W w_of_EE_identity w_of_WEx_identity using fun i => e i (Finset.mem_univ i)
  exact a2 (z W w_of_EE_identity a w_of_WEx_identity)

theorem exists_intermediate_subspace_bounded_codim (f : symplectic_structure) (lv : OpSubgroupStructure g M) {Z P : Set (triplet_structure g)} {b : ℕ} (hb : ∀ W, Sub M W → W ⊆ Z → good_dim M W ≤ b)
    (hP : Sub M P) (s : P ⊆ Z) : ∃ W, good_pair_relation M Z W ∧ P ⊆ W ∧ relation_monotone_zero_level M W ≤ relation_monotone_zero_level M P := by
  have n1 := (f.height_bound_implies_2 _ _ _ (f.dimension_equals_height _ _ _ _ _ (f.exists_reduction g M _ lv.1)).1).2.2.2.2
  have extract_witness_from_existential_bounded_field_degree_framework : BddAbove {n | ∃ W, (Sub M W ∧ W ⊆ Z ∧ P ⊆ W ∧ relation_monotone_zero_level M W ≤ relation_monotone_zero_level M P) ∧ good_dim M W = n} :=
    ⟨b, by rintro _ ⟨W, w, rfl⟩; exact hb W w.1 w.2.1⟩
  obtain ⟨W, w, e⟩ := Nat.sSup_mem (by exact ⟨_, P, ⟨hP, s, subset_rfl, le_rfl⟩, rfl⟩) extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨W, ⟨w.1, w.2.1, fun W' a b c => lt_of_not_ge fun d => ?_⟩, w.2.2⟩
  have h1 : good_dim M W < good_dim M W' := (n1 W w.1).2 W' a b
  have h2 := le_csSup extract_witness_from_existential_bounded_field_degree_framework ⟨W', ⟨a, c, w.2.2.1.trans b.1, d.trans w.2.2.2⟩, rfl⟩
  omega

theorem subfield_closure_properties (f : symplectic_structure) (lv : OpSubgroupStructure g M) {K : Subfield ℂ} (hK : IsAlgClosed K) {p : triplet_structure g} (hp : p ∈ symm_implies g) :
    Sub M (F.unit_avoidance_subset (symm_implies g) (rational_theta_series M) K p) ∧ F.unit_avoidance_subset (symm_implies g) (rational_theta_series M) K p ⊆ neighborhood_set_construction M p ∧
      ∀ W, p ∈ W → W ⊆ F.unit_avoidance_subset (symm_implies g) (rational_theta_series M) K p → relation_monotone_zero_level M W = sd p - good_dim M W := by
  have product_height := f.exists_reduction g M _ lv.1
  have sp := f.linearization_hypotheses g M _ lv.1 lv.2
  obtain ⟨a, b⟩ := (f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ product_height sp).2.1 K hK p hp
  refine ⟨((f.lie_adjoint_bilinear_forms _ _ _ _ _ product_height).2 (sp.sub _ sp.top).2 K hK p hp).1, a, fun W x y => ?_⟩
  rw [← ((f.spec_condition_b_2 g M _ lv.1).2.2 p hp).2.1]
  exact b W x y

theorem dimension_lower_bound_homogeneous_polynomial_nonvanishing (f : symplectic_structure) (lv : OpSubgroupStructure g M) {W : Set (triplet_structure g)} (hW : Sub M W) {p : triplet_structure g} (hp : p ∈ W) :
    (sd p : ℤ) - good_dim M W ≤ relation_monotone_zero_level M W := by
  have product_height := f.exists_reduction g M _ lv.1
  obtain ⟨a, b, -⟩ := (f.spec_condition_b_2 g M _ lv.1).2.2 p (v_subset_x hW.1 hp)
  obtain ⟨S, s1, s2, cancellation_mod_three⟩ := Nat.sInf_mem (s := {n | ∃ S, schneider_transcendence_height (lift_matrix_invariance g M) S ∧ W ⊆ S ∧ dim (unrestricted_homogeneous_eval_set M) S = n})
    ⟨_, _, (f.linearization_hypotheses g M _ lv.1 lv.2).top, v_subset_x hW.1, rfl⟩
  have : good_dim M (neighborhood_set_construction M p) ≤ good_dim M S := (f.height_bound_implies_2 _ _ _ (f.dimension_equals_height _ _ _ _ _ product_height).1).2.2.2.1 _ _ (a.2 ⟨s1, s2 hp⟩)
  rw [relation_monotone_zero_level, codimension_irreducible_component_dimension_3, ← cancellation_mod_three, ← b]
  exact sub_le_sub_right (Nat.cast_le.2 this) _

theorem build_triple (f : symplectic_structure) (alg : primality_on_support) (lv : OpSubgroupStructure g M) {V : Set (triplet_structure g)} {𝔩 : Lie g} {τ₀ q : triplet_structure g} (n : compatible_tau_lie 𝔩 τ₀)
    (hV : V ⊆ jet_universe_contains_special_set (lift_matrix_invariance g M) (shifted_set 𝔩 τ₀)) (hq : q ∈ shifted_set 𝔩 τ₀) :
    relation_monotone_zero_level M V + good_dim M V + Module.finrank ℂ ↥(slice 𝔩 q ⊓ slice (minimal_sub_object q) q) ≤ sd q + product_height 𝔩 τ₀ := by
  obtain ⟨a1, a2, a3⟩ := (f.galois_gl_finite_fiber_2 g 𝔩 τ₀ n).2.1 q hq
  obtain ⟨𝔥, bound_iterated, k_leq_R_bound, -, card_le_two_pow_T⟩ := (f.lie_decomp_2 g q).2.2.1 𝔩 a1
  obtain ⟨c1, c2, -⟩ := (f.lie_decomp_2 g q).2.1 𝔥 bound_iterated
  rw [a2, c2] at k_leq_R_bound
  have := Nat.sInf_le (s := {n | ∃ S, schneider_transcendence_height (lift_matrix_invariance g M) S ∧ V ⊆ S ∧ dim (unrestricted_homogeneous_eval_set M) S = n})
    ⟨_, ((f.spec_condition_b_2 g M _ lv.1).1 _).2 ⟨𝔥, q, bound_iterated, rfl⟩, fun x hx =>
      let ⟨γ, u, y, v, w⟩ := hV hx; ⟨γ, u, y, k_leq_R_bound v, w⟩, ((alg g M _ lv.1).1 𝔥 q c1).2⟩
  rw [relation_monotone_zero_level, codimension_irreducible_component_dimension_3, sub_add_cancel]
  omega

theorem main_result_homogeneous_polynomial_nonvanishing (f : symplectic_structure) (alg : primality_on_support) : implication_to_submodule_condition := by
  intro fromBlocks_2 up low gen cut g j M μ δ ω R V lv step_function_half hR hM hω hj hV few_optimal_unfold deg
  classical
  obtain ⟨K, K1, K2⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K := by
    haveI := lie_ideal_chart_cover_axioms_bundle.subfield_closure_countable_algebraic_closure_countability_3 ∅
    exact ⟨_, lie_ideal_chart_cover_axioms_bundle.algebraic_closure_countable_algebraic_closure_countability_3 (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)),
      lie_ideal_chart_cover_axioms_bundle.algebraic_closure_is_alg_closed_algebraic_closure_countability_3 _⟩
  have sV := v_subset_x hV.1
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z, Z = {T ∈ symm_implies (j * g) | ∀ P ∈ {P : MvPolynomial (separating_model_data (j * g) M) ℂ | complex_structure_matrix has_rational_scaling δ P ∧
    ∀ T ∈ reindex_family_via_equiv_structure_transfer_via_reindexing '' {τ : Fin j → triplet_structure g | ∀ i, τ i ∈ V}, eval (rational_theta_series M T) P = 0}, eval (rational_theta_series M T) P = 0} := ⟨_, rfl⟩
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := few_optimal_unfold Z ⟨_, fun P h => h.1, one_point_weighted_sum_probabilistic_independence_bounds⟩
  have single_derivation : ∀ W, Sub M W → W ⊆ Z → good_dim M W ≤ μ + j * good_dim M V := fun W a b => dim_bound_for_special_set f step_function_half a (K := has_rational_scaling) (ω := δ) fun c => by
    obtain ⟨e, P, e1, P0, ⟨⟨n, n1, shift_two⟩, cf⟩, z⟩ := deg c
    refine ⟨e, P, e1, P0, ⟨⟨n, n1, shift_two⟩, cf⟩, fun T hT => ?_⟩
    rw [← eval_rename]
    exact (one_point_weighted_sum_probabilistic_independence_bounds.subset (b hT)).2 _ ⟨⟨⟨n, n1.trans (Nat.cast_le.1 e1), shift_two.rename_isHomogeneous⟩, rename_preserves_coeff_property c cf⟩,
      fun T' h => by rw [eval_rename]; exact z T' h⟩
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ 𝔩 τ, compatible_tau_lie 𝔩 τ ∧ V ⊆ jet_universe_contains_special_set (lift_matrix_invariance g M) (shifted_set 𝔩 τ) ∧ product_height 𝔩 τ = k := by
    obtain ⟨-, -, 𝔰, a, b, -⟩ := (f.lie_decomp_2 g x).2.2.2 (sV hx)
    obtain ⟨c1, c2, -⟩ := (f.lie_decomp_2 g x).2.1 𝔰 a
    exact ⟨_, 𝔰, x, c1, fun y hy => ⟨1, one_mem _, y, c2 ▸ b ▸ sV hy, (group_action_identity_group_action_lie_algebra_3 f.gram_det_bounds y).symm⟩, rfl⟩
  obtain ⟨𝔩, τ₀, n, hl, eval_poly_mv_at⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen g j M (fun _ => V) K lv step_function_half K1 K2 fun _ => hV
  have lo := low g j M V p₀ _ lv hV (fun i => (g1 i).1) (fun coset_elem τ a b => Nat.find_min' ex ⟨coset_elem, τ, a, b, rfl⟩)
    fun τ h => (subfield_closure_properties f step_function_half K2 ((fromBlocks_2 g j).1 p₀ fun i => sV (g1 i).1).1).2.1 (g2 τ h)
  rw [← eval_poly_mv_at] at lo
  obtain ⟨Θ, k, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := existence_vanishing_polynomial_homogeneous_polynomial_nonvanishing fromBlocks_2 hV (E 1 R) (one_le_I_one.toFinset.filter fun W => reindex_family_via_equiv_structure_transfer_via_reindexing p₀ ∉ W) fun W m => by
    obtain ⟨m1, double_poly_map⟩ := Finset.mem_filter.1 m
    have ad_J_is_idempotent_cubed := one_le_I_one.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := cut _ M ω R W step_function_half hR hM hω ad_J_is_idempotent_cubed.1 (positive_definite_preserved_by W ad_J_is_idempotent_cubed)
    by_contra hc
    refine double_poly_map (c2.superset ⟨((fromBlocks_2 g j).1 p₀ fun i => sV (g1 i).1).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  refine dimension_bound_from_vanishing fromBlocks_2 hV (t1.trans ?_) t2 sum_bounded_by_next_growth fun W hW τ hτ => ?_
  · have : (one_le_I_one.toFinset.filter fun W => reindex_family_via_equiv_structure_transfer_via_reindexing p₀ ∉ W).card ≤ R :=
      (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ one_le_I_one ▸ one_le_two_pow_nat).trans hω)
    exact approximate_function (k := 1) hR ((Le.mul (Le.le_of_le_R (le_R_implies_le_E 1 this)) (Le.le_of_le_R le_rfl) : Le 1 _ _).mono)
  obtain ⟨p, h1, h2, h3⟩ := gen g j M W K lv step_function_half K1 K2 fun i => (hW i).1
  have complex_coeq_id := fun i => (hW i).2.1 (h1 i).1
  have bp := ((fromBlocks_2 g j).1 p fun i => sV (complex_coeq_id i)).1
  obtain ⟨d1, -, d2⟩ := subfield_closure_properties f step_function_half K2 bp
  obtain ⟨W', w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := exists_intermediate_subspace_bounded_codim f step_function_half single_derivation d1 fun T hT => one_point_weighted_sum_probabilistic_independence_bounds.superset ⟨hT.1, fun P ⟨⟨⟨n, _, shift_two⟩, cf⟩, z⟩ =>
    hT.2 _ ⟨n, P, shift_two, fun m => let ⟨q, e⟩ := cf m; e ▸ SubfieldClass.ratCast_mem K q, rfl⟩ (z _ ⟨p, complex_coeq_id, rfl⟩)⟩
  refine opaque_implication_3 W' (Finset.mem_filter.2 ⟨one_le_I_one.mem_toFinset.2 w_of_EE_identity, fun m => ?_⟩) _ (w_of_WEx_identity (h2 τ hτ))
  choose γ _ q q_bracket_bound pm_identity using fun i => hl (complex_coeq_id i)
  obtain ⟨γ', hγ⟩ := (fromBlocks_2 g j).2.2 γ
  have e1 : sd (reindex_family_via_equiv_structure_transfer_via_reindexing p) = sd (reindex_family_via_equiv_structure_transfer_via_reindexing q) := by
    rw [funext pm_identity, ← hγ q fun i => (q_bracket_bound i).1]
    exact sd_decreases_under_group_action f.gram_det_bounds f.equivariance_axiom γ' ((fromBlocks_2 g j).1 q fun i => (q_bracket_bound i).1).1
  have u := up g j 𝔩 τ₀ q n q_bracket_bound
  have s1 : ∑ i, (Module.finrank ℂ ↥(slice 𝔩 (q i) ⊓ slice (minimal_sub_object (q i)) (q i)) + (good_dim M V + 1)) ≤
      ∑ i, (good_dim M (W i) + product_height 𝔩 τ₀) := Finset.sum_le_sum fun i _ => by
    have a := build_triple f alg lv n hl (q_bracket_bound i)
    have b := (subfield_closure_properties f lv K2 (sV (complex_coeq_id i))).2.2 _ (h1 i).1 (h1 i).2
    have c := (hW i).2.2
    have d : sd (p i) = sd (q i) := by rw [pm_identity i]; exact sd_decreases_under_group_action f.gram_det_bounds f.equivariance_axiom _ (q_bracket_bound i).1
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s1
  have a := dimension_lower_bound_homogeneous_polynomial_nonvanishing f step_function_half w_of_EE_identity.1 m
  have b := single_derivation W' w_of_EE_identity.1 w_of_EE_identity.2.1
  have c := d2 _ (by exact ⟨bp, fun _ _ h => h⟩) subset_rfl
  omega

end approximation_growth_bounds.U.degree_growth_transfer
