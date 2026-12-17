import Proofs.alg_closure_adjoin_properties
import Proofs.homogeneous_poly_degree_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.factorization_condition_graded_factorization_step
open matrix_quadratic_form_bounds MvPolynomial
open Function hiding eval
open approximation_growth_bounds (symplectic_structure)
open theta_series_lie_algebra (hom_preserves_smul)
open theta_series_lie_algebra.siegel_parabolic_covering (v_subset_x)
open matrix_quadratic_form_bounds.F (theta_specialization unit_avoidance_subset)
variable {P κ : Type} {j k : ℕ} {Y : Set P} {𝒯 : Finset (Finset κ)} (θ : P → κ → ℂ)

abbrev nat_poly_bound_growth_bound_predicates (τ : Fin j → P) (c : Fin j → κ) : ℂ := ∏ i, θ (τ i) (c i)
abbrev pi_type_subset (j : ℕ) (Y : Set P) : Set (Fin j → P) := Set.univ.pi fun _ => Y
theorem product_update_split {W : Fin j → Set P} {τ : Fin j → P} (h : τ ∈ Set.univ.pi W) {i : Fin j} {x : P} (hx : x ∈ W i) :
    update τ i x ∈ Set.univ.pi W := fun l _ => by
  by_cases e : l = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact h l trivial
theorem rescaled_function {Q : MvPolynomial (Fin j → κ) ℂ} (h : Q.IsHomogeneous k) (τ : Fin j → P) (i : Fin j) :
    ∃ Q' : MvPolynomial κ ℂ, Q'.IsHomogeneous k ∧ ∀ x, eval (θ x) Q' = eval (nat_poly_bound_growth_bound_predicates θ (update τ i x)) Q := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) * X (c i)) Q, by
    simpa only [one_mul] using h.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · Q) (funext fun c => ?_))
  change eval (θ x) _ = _
  rw [nat_poly_bound_growth_bound_predicates, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self, map_mul, eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)])
theorem build_triple {Q : MvPolynomial κ ℂ} (h : Q.IsHomogeneous k) (c : Fin j → κ) (i : Fin j) (τ : Fin j → P) :
    eval (nat_poly_bound_growth_bound_predicates θ τ) (rename (update c i) Q) = (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) ^ k * eval (θ (τ i)) Q := by
  rw [eval_rename, ← hom_preserves_smul h]
  refine congrArg (eval · Q) (funext fun t => ?_)
  change ∏ l, θ (τ l) (update c i t l) = _ * _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)])
theorem zero_set_periodic_point_existence {Q : MvPolynomial κ ℂ} (h : Q.IsHomogeneous k) (a : Prop) : F.ring_like_structure_on_relation Y (theta_specialization θ) {x ∈ Y | a → eval (θ x) Q = 0} :=
  ⟨{f | a ∧ f = fun τ => eval (θ τ) Q}, fun _ e => ⟨k, Q, h, fun _ => trivial, e.2⟩, Set.ext fun x => and_congr_right fun _ =>
    ⟨fun u f e => by rw [e.2]; exact u e.1, fun u e => u _ ⟨e, rfl⟩⟩⟩
variable {θ}
theorem dimension_bound_from_vanishing {Θ : MvPolynomial (Fin j → κ) ℂ} (hΘ : Θ.IsHomogeneous k) {V S : Set P} {p : Fin j → P} (m : p ∈ pi_type_subset j V)
    (nz : eval (nat_poly_bound_growth_bound_predicates θ p) Θ ≠ 0) (s : S ⊆ V) (z : ∀ τ ∈ pi_type_subset j S, eval (nat_poly_bound_growth_bound_predicates θ τ) Θ = 0) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ (∃ y ∈ V, eval (θ y) Q ≠ 0) ∧ ∀ y ∈ S, eval (θ y) Q = 0 := by
  by_contra hn
  have key : ∀ t : Finset (Fin j), ∃ a ∈ pi_type_subset j V, eval (nat_poly_bound_growth_bound_predicates θ a) Θ ≠ 0 ∧ ∀ i ∈ t, a i ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨p, m, nz, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, q_bracket_bound, pm_identity⟩ := rescaled_function θ hΘ a i
      by_contra hc
      refine hn ⟨Q, q_bracket_bound, ⟨a i, a1 i trivial, by rwa [pm_identity, update_eq_self]⟩, fun x hx => by_contra fun x0 =>
        hc ⟨_, product_update_split a1 (i := i) (s hx), pm_identity x ▸ x0, fun l hl => ?_⟩⟩
      rw [update_apply]
      split_ifs with h
      exacts [hx, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  exact a2 (z a fun i _ => e i (Finset.mem_univ i))
theorem exists_intermediate_subspace_bounded_codim (n1 : F.height_bound_implications) {𝓕 : Set (P → ℂ)} (no : F.filter_structure_irreducible_component_dimension_3 Y 𝓕) (is_toric_image_set : Set P → Prop) {V W₀ : Set P} (h : F.is_irreducible_component_irreducible_component_dimension_3 Y 𝓕 W₀)
    (s : W₀ ⊆ V) : ∃ W, W₀ ⊆ W ∧ F.is_maximal_irreducible_in Y 𝓕 is_toric_image_set V W ∧ F.codimension_irreducible_component_dimension_3 Y 𝓕 is_toric_image_set W ≤ F.codimension_irreducible_component_dimension_3 Y 𝓕 is_toric_image_set W₀ := by
  have extract_witness_from_existential_bounded_field_degree_framework : BddAbove (F.dim Y 𝓕 '' {W | F.is_irreducible_component_irreducible_component_dimension_3 Y 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ F.codimension_irreducible_component_dimension_3 Y 𝓕 is_toric_image_set W ≤ F.codimension_irreducible_component_dimension_3 Y 𝓕 is_toric_image_set W₀}) :=
    ⟨F.dim Y 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 P Y 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨W, w_of_WEx_identity, ⟨w_of_EE_identity, W_cubed_zero, fun W' u v w => lt_of_le_of_lt W_Ex_zero_if_EE_eigen (not_le.1 fun z => ?_)⟩, W_Ex_zero_if_EE_eigen⟩
  exact absurd (((n1 P Y 𝓕 no).2.2.2.2 W w_of_EE_identity).2 W' u v) (not_lt.2 ((le_csSup extract_witness_from_existential_bounded_field_degree_framework ⟨W', ⟨u, w_of_WEx_identity.trans v.le, w, z⟩, rfl⟩).trans e.ge))
theorem codimension_dim_inequality {𝓕 : Set (P → ℂ)} {is_toric_image_set : Set P → Prop} {S W : Set P} (h : is_toric_image_set S) (w : W ⊆ S) :
    F.codimension_irreducible_component_dimension_3 Y 𝓕 is_toric_image_set W ≤ F.dim Y 𝓕 S - F.dim Y 𝓕 W ∧ ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ F.codimension_irreducible_component_dimension_3 Y 𝓕 is_toric_image_set W = F.dim Y 𝓕 S - F.dim Y 𝓕 W := by
  obtain ⟨T, a, b, c⟩ := Nat.sInf_mem (s := {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ F.dim Y 𝓕 S = n}) ⟨_, S, h, w, rfl⟩
  exact ⟨sub_le_sub_right (Nat.cast_le.2 (Nat.sInf_le (s := {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ F.dim Y 𝓕 S = n}) ⟨S, h, w, rfl⟩)) _,
    T, a, b, by rw [c]; rfl⟩
theorem val_eval_in_subring {Z : Set (Fin j → P)} (h : F.ring_like_structure_on_relation (pi_type_subset j Y) (theta_specialization (nat_poly_bound_growth_bound_predicates θ)) Z) {τ : Fin j → P} (m : τ ∈ pi_type_subset j Y) (i : Fin j) :
    F.ring_like_structure_on_relation Y (theta_specialization θ) {x ∈ Y | update τ i x ∈ Z} := by
  obtain ⟨T, t1, rfl⟩ := h
  refine ⟨(fun f x => f (update τ i x)) '' T, ?_, Set.ext fun x => and_congr_right fun hx => ?_⟩
  · rintro _ ⟨f, a, rfl⟩
    obtain ⟨k, Q, q_bracket_bound, -, rfl⟩ := t1 a
    obtain ⟨Q', a, b⟩ := rescaled_function θ q_bracket_bound τ i
    exact ⟨k, Q', a, fun _ => trivial, funext fun x => by beta_reduce; exact (b x).symm⟩
  · rw [Set.forall_mem_image]
    exact ⟨fun u f a => u.2 f a, fun u => ⟨product_update_split m hx, fun f a => u a⟩⟩
theorem membership_via_coordinate_equivalence {Z : Set (Fin j → P)} (h : F.ring_like_structure_on_relation (pi_type_subset j Y) (theta_specialization (nat_poly_bound_growth_bound_predicates θ)) Z) {p p' : Fin j → P} (m : p ∈ pi_type_subset j Y) (m' : p' ∈ Z)
    (e : ∀ i, valid_params_probabilistic_independence_bounds (θ (p i)) (θ (p' i))) : p ∈ Z := by
  obtain ⟨T, t1, rfl⟩ := h
  choose s s0 s1 using e
  refine ⟨m, fun f a => ?_⟩
  obtain ⟨k, Q, q_bracket_bound, -, rfl⟩ := t1 a
  have z := m'.2 _ a
  beta_reduce at z ⊢
  rw [show nat_poly_bound_growth_bound_predicates θ p' = (∏ i, s i) • nat_poly_bound_growth_bound_predicates θ p from funext fun c => by simp [nat_poly_bound_growth_bound_predicates, s1, Finset.prod_mul_distrib], hom_preserves_smul q_bracket_bound] at z
  exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => s0 i))
variable (monomial_to_poly : F.presentation_data_descent_data_frobenius_lifting Y θ 𝒯) {W : Fin j → Set P}
include monomial_to_poly
theorem at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_2 (h : ∀ i, F.ring_like_structure_on_relation Y (theta_specialization θ) (W i)) : F.ring_like_structure_on_relation (pi_type_subset j Y) (theta_specialization (nat_poly_bound_growth_bound_predicates θ)) (Set.univ.pi W) := by
  refine ⟨{f | f ∈ theta_specialization (nat_poly_bound_growth_bound_predicates θ) ∧ ∀ p ∈ Set.univ.pi W, f p = 0}, fun _ a => a.1, Set.ext fun p =>
    ⟨fun m => ⟨fun i _ => v_subset_x (h i) (m i trivial), fun f a => a.2 p m⟩, fun m i _ => ?_⟩⟩
  obtain ⟨T, t1, t2⟩ := h i
  refine t2.ge ⟨m.1 i trivial, fun f a => ?_⟩
  obtain ⟨k, Q, q_bracket_bound, -, rfl⟩ := t1 a
  choose c hc using fun l => ne_iff.1 (monomial_to_poly.ne _ (m.1 l trivial))
  have z := m.2 (fun τ => eval (nat_poly_bound_growth_bound_predicates θ τ) (rename (update c i) Q)) ⟨⟨k, _, q_bracket_bound.rename_isHomogeneous, fun _ => trivial, rfl⟩, fun q hq => by
    have u := (t2.le (hq i trivial)).2 _ a
    beta_reduce at u ⊢
    rw [build_triple θ q_bracket_bound, u, mul_zero]⟩
  beta_reduce at z ⊢
  rw [build_triple θ q_bracket_bound] at z
  exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hc l))
theorem at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_3 (h : ∀ i, F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) (W i)) : F.is_irreducible_component_irreducible_component_dimension_3 (pi_type_subset j Y) (theta_specialization (nat_poly_bound_growth_bound_predicates θ)) (Set.univ.pi W) := by
  have c := at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_2 monomial_to_poly fun i => (h i).1
  refine ⟨c, Set.univ_pi_nonempty_iff.2 fun i => (h i).2.1, fun A B hA hB s => by_contra fun hn => ?_⟩
  have key : ∀ t : Finset (Fin j), ∃ a ∈ Set.univ.pi W, ∃ b ∈ Set.univ.pi W, a ∉ A ∧ b ∉ B ∧ ∀ i ∈ t, a i = b i := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := Set.not_subset.1 (not_or.1 hn).1
      obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := Set.not_subset.1 (not_or.1 hn).2
      exact ⟨a, a1, b, bound_iterated, a2, k_leq_R_bound, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, b, bound_iterated, a2, k_leq_R_bound, e⟩ := ih
      obtain ⟨x, x1, c0_prime_bound⟩ := Set.not_subset.1 fun u => ((h i).2.2 _ _ (val_eval_in_subring hA (v_subset_x c a1) i) (val_eval_in_subring hB (v_subset_x c bound_iterated) i) u).elim
        (fun v => a2 (by simpa using (v (a1 i trivial)).2)) fun v => k_leq_R_bound (by simpa using (v (bound_iterated i trivial)).2)
      have combined_right_adjustment := v_subset_x (h i).1 x1
      refine ⟨_, product_update_split a1 x1, _, product_update_split bound_iterated x1, fun v => c0_prime_bound (Or.inl ⟨combined_right_adjustment, v⟩), fun v => c0_prime_bound (Or.inr ⟨combined_right_adjustment, v⟩), fun l hl => ?_⟩
      simp only [update_apply]
      split_ifs with u
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left u)]
  obtain ⟨a, a1, b, -, a2, k_leq_R_bound, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact (s a1).elim a2 k_leq_R_bound
theorem exists_shifted (j : ℕ) : ∃ hl_bound, F.presentation_data_descent_data_frobenius_lifting (pi_type_subset j Y) (nat_poly_bound_growth_bound_predicates θ) hl_bound := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin j => 𝒯).image Fintype.piFinset, fun z h h0 => ?_, fun z h => ?_, ?_⟩
  · choose c hc using fun i => ne_iff.1 (monomial_to_poly.ne _ (h i trivial))
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hc i) (congrFun h0 c)
  · choose T hT hT' using fun i => monomial_to_poly.Z_F_family _ (h i trivial)
    exact ⟨Fintype.piFinset T, Finset.mem_image.2 ⟨T, Fintype.mem_piFinset.2 hT, rfl⟩, Finset.prod_ne_zero_iff.2 fun c hc =>
      Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.1 (hT' i) _ (Fintype.mem_piFinset.1 hc i)⟩
  rintro x x0 ⟨T', m, hx⟩ rel
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 m
  replace hT := Fintype.mem_piFinset.1 hT
  obtain ⟨c0, hc0, Z_F_family⟩ : ∃ c0 : Fin j → κ, x c0 ≠ 0 ∧ ∀ i, ∃ S ∈ 𝒯, ∏ t ∈ S, x (update c0 i t) ≠ 0 := by
    by_cases hE : ∃ l, T l = ∅
    · obtain ⟨l, hl⟩ := hE
      obtain ⟨c0, hc0⟩ := ne_iff.1 x0
      exact ⟨c0, hc0, fun _ => ⟨∅, hl ▸ hT l, by simp⟩⟩
    choose c hc using fun l => Finset.nonempty_iff_ne_empty.2 fun e => hE ⟨l, e⟩
    have u := Finset.prod_ne_zero_iff.1 hx
    refine ⟨c, u _ (Fintype.mem_piFinset.2 hc), fun i => ⟨T i, hT i, Finset.prod_ne_zero_iff.2 fun t ht =>
      u _ (Fintype.mem_piFinset.2 fun l => ?_)⟩⟩
    by_cases h : l = i
    · subst h; rwa [update_self]
    · rw [update_of_ne h]; exact hc l
  have slice_by_index : ∀ c d : Fin j → κ, ∀ i, x c * x d = x (update c i (d i)) * x (update d i (c i)) := fun c d i => by
    have h := rel (1 + 1) (X c * X d - X (update c i (d i)) * X (update d i (c i)))
      (((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ d)).sub ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))) fun τ _ => by
        simp only [map_sub, map_mul, eval_X, nat_poly_bound_growth_bound_predicates, ← Finset.prod_mul_distrib]
        refine sub_eq_zero.2 (Finset.prod_congr rfl fun l _ => ?_)
        by_cases h : l = i
        · subst h; simp [mul_comm]
        · simp [update_of_ne h]
    simpa only [map_sub, map_mul, eval_X, sub_eq_zero] using h
  have dec : ∀ c : Fin j → κ, ∀ s : Finset (Fin j), x c * x c0 ^ s.card =
      x (fun l => if l ∈ s then c0 l else c l) * ∏ i ∈ s, x (update c0 i (c i)) := fun c s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ, ← mul_assoc, ih, Finset.prod_insert hi]
      have h := slice_by_index (fun l => if l ∈ s then c0 l else c l) c0 i
      rw [show update (fun l => if l ∈ s then c0 l else c l) i (c0 i) = fun l => if l ∈ insert i s then c0 l else c l from
        funext fun l => by
          by_cases hl : l = i
          · subst hl; simp
          · simp [update_of_ne hl, Finset.mem_insert, hl]] at h
      simp only [hi, ↓reduceIte] at h
      linear_combination (∏ i ∈ s, x (update c0 i (c i))) * h
  choose τ hτ s s0 hs using fun i => monomial_to_poly.image (fun t => x (update c0 i t)) (fun h => hc0 (by simpa using congrFun h (c0 i))) (Z_F_family i)
    fun k Q hQ hV => (eval_rename _ _ _).symm.trans (rel k (rename (update c0 i) Q) hQ.rename_isHomogeneous fun τ m =>
      (build_triple θ hQ c0 i τ).trans (mul_eq_zero_of_right _ (hV _ (m i trivial))))
  refine ⟨τ, fun i _ => hτ i, x c0 * (x c0 ^ j)⁻¹ * ∏ i, s i, mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hc0)))
    (Finset.prod_ne_zero_iff.2 fun i _ => s0 i), funext fun c => ?_⟩
  have hd := dec c Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at hd
  have hu : ∏ i, x (update c0 i (c i)) = (∏ i, s i) * ∏ i, θ (τ i) (c i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun (hs i) (c i)
  change x c = _ * ∏ i, θ (τ i) (c i)
  rw [← mul_inv_cancel_right₀ (pow_ne_zero j hc0) (x c), hd, hu]
  ring
variable [Fintype κ] (fx : symplectic_structure)
include fx
theorem dim_lower_bound_pi_product (n : ℕ) : ∀ W : Fin j → Set P, (∀ i, F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) (W i)) → n ≤ ∑ i, F.dim Y (theta_specialization θ) (W i) →
    n ≤ F.dim (pi_type_subset j Y) (theta_specialization (nat_poly_bound_growth_bound_predicates θ)) (Set.univ.pi W) := by
  obtain ⟨hl_bound, h_exists_13⟩ := exists_shifted monomial_to_poly j
  have n1 := (fx.height_bound_implies_2 _ _ _ (fx.dimension_equals_height _ _ _ _ _ monomial_to_poly).1).2.2.2.2
  induction n with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ n ih =>
    intro W hW l
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, F.dim Y (theta_specialization θ) (W i) ≠ 0 by omega)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hi
    obtain ⟨W', a, b, c⟩ : ∃ W', F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) W' ∧ W' ⊂ W i ∧ d ≤ F.dim Y (theta_specialization θ) W' := by
      have h := (n1 _ (hW i)).1.1
      rw [hd] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    have s : ∀ l, F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) (update W i W' l) ∧ update W i W' l ⊆ W l := fun l => by
      by_cases h : l = i
      · subst h; rw [update_self]; exact ⟨a, b.le⟩
      · rw [update_of_ne h]; exact ⟨hW l, subset_rfl⟩
    obtain ⟨x, x1, c0_prime_bound⟩ := Set.exists_of_ssubset b
    obtain ⟨τ, m⟩ := (at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_3 monomial_to_poly hW).2.1
    refine lt_of_le_of_lt (ih _ (fun l => (s l).1) ?_) (((fx.height_bound_implies_2 _ _ _ (fx.dimension_equals_height _ _ _ _ _ h_exists_13).1).2.2.2.2 _
      (at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_3 monomial_to_poly fun l => (s l).1)).2 _ (at_shifted_theta_pi_homogeneous_polynomial_separation_and_dimension_bounds_3 monomial_to_poly hW) ⟨Set.pi_mono fun l _ => (s l).2, fun u => c0_prime_bound (by simpa using u (product_update_split m x1) i trivial)⟩)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at l
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, Finset.sum_congr rfl
      (g := fun l => F.dim Y (theta_specialization θ) (W l)) fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
    omega
theorem gen {V : Set P} (hV : F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) V) {𝒮 : Set (Set P)} (c : 𝒮.Countable) (h : ∀ S ∈ 𝒮, F.ring_like_structure_on_relation Y (theta_specialization θ) S) :
    ∃ p ∈ V, ∀ S ∈ 𝒮, p ∈ S → V ⊆ S := by
  have : ∀ S ∈ 𝒮, ∃ t : Set ℂ, t.Countable ∧ ∀ K, t ⊆ K → ∀ p ∈ S, V ⊆ unit_avoidance_subset Y θ K p → V ⊆ S := fun S m => by
    by_cases e : V ⊆ S
    · exact ⟨∅, Set.countable_empty, fun _ _ _ _ _ => e⟩
    obtain ⟨x, x1, c0_prime_bound⟩ := Set.not_subset.1 e
    obtain ⟨T, t1, rfl⟩ := h S m
    obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f x ≠ 0 := by_contra fun hn => c0_prime_bound ⟨v_subset_x hV.1 x1, fun f a => by_contra fun b => hn ⟨f, a, b⟩⟩
    obtain ⟨k, Q, q_bracket_bound, -, pm_identity⟩ := t1 f1
    exact ⟨Set.range fun m => Q.coeff m, Set.countable_range _, fun K u p v w =>
      absurd ((w x1).2 f ⟨k, Q, q_bracket_bound, fun m => u ⟨m, rfl⟩, pm_identity⟩ (v.2 f f1)) f2⟩
  choose! t t1 t2 using this
  obtain ⟨p, a, b⟩ := (fx.lie_adjoint_bilinear_forms _ _ _ _ _ monomial_to_poly).1 V (⋃ S ∈ 𝒮, t S) hV (c.biUnion t1)
  exact ⟨p, a, fun S m u => t2 S m _ (Set.subset_biUnion_of_mem (u := t) m) p u b⟩
theorem dim_bound_for_special_set {V : Set P} (hV : F.is_irreducible_component_irreducible_component_dimension_3 Y (theta_specialization θ) V) {w : ℕ} (h : ∀ c : Fin (w + 2) → κ, ∃ Q : MvPolynomial (Fin (w + 2)) ℂ,
    Q ≠ 0 ∧ (∃ k, Q.IsHomogeneous k) ∧ ∀ p ∈ V, eval (θ p ∘ c) Q = 0) : F.dim Y (theta_specialization θ) V ≤ w := by
  obtain ⟨p, m⟩ := hV.2.1
  obtain ⟨c₀, hc⟩ := ne_iff.1 (monomial_to_poly.ne p (v_subset_x hV.1 m))
  rw [(fx.dimension_equals_height _ _ _ _ _ monomial_to_poly).2 V c₀ hV ⟨p, m, hc⟩]
  by_contra hn
  obtain ⟨I, hI⟩ := ((fx.smoothness_lifted_2 κ _ (((fx.clifford_identities _ _ _ _ _ monomial_to_poly).2 c₀).1 V hV ⟨p, m, hc⟩).1).1 (w + 1)).1 (not_le.1 hn)
  obtain ⟨Q, q0, ⟨k, q_bracket_bound⟩, pm_identity⟩ := h (Fin.cons c₀ I)
  obtain ⟨R, -, r⟩ := theta_series_lie_algebra.lie_ideal_dimension_bounds.aeval_is_polynomial_function (P := Q) le_rfl (Fin.cons (α := fun _ => ℂ ⊕ Fin (w + 1)) (.inl 1) .inr)
  have sc : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun i => x i.succ / x 0) R = (x 0)⁻¹ ^ k * eval x Q := fun x z => by
    rw [← hom_preserves_smul q_bracket_bound, ← r]
    refine congrArg (eval · Q) (funext fun i => ?_)
    refine Fin.cases (by simp [z]) (fun i => by simp [div_eq_inv_mul]) i
  have pair_relation_def : R = 0 := hI R (by
    rintro _ ⟨T, t, rfl⟩
    exact (eval_rename I _ R).trans ((sc (θ T ∘ Fin.cons c₀ I) t.2).trans (by rw [pm_identity T t.1, mul_zero])))
  obtain ⟨x, hx⟩ : ∃ x, eval x (X 0 * Q) ≠ 0 := by_contra fun hn => mul_ne_zero (X_ne_zero 0) q0
    (MvPolynomial.funext fun x => not_not.1 fun z => hn ⟨x, z⟩)
  rw [map_mul, eval_X, mul_ne_zero_iff] at hx
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx.1)) hx.2 ((sc x hx.1).symm.trans (by rw [pair_relation_def, map_zero]))
end diophantine_approximation_bounds_7.factorization_condition_graded_factorization_step
