import Proofs.filtration_integral_dependence

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.independence_nonvanishing_properties
open MvPolynomial scaled_convexity_bound
open matrix_quadratic_form_bounds.F

variable {A ι : Type} {𝓕 : ℕ → Set (A → ℂ)} {Z Z' : Set A} {V : Set (A → ℂ)} {m m' w w₀ k a b : ℕ} {f s : A → ℂ}
theorem independent_on_Z_from_linear_independence [Fintype ι] (g : ι → A → ℂ) (h : ∀ i, g i ∈ V) (l : ∀ c : ι → ℂ, (∀ y ∈ Z, ∑ i, c i * g i y = 0) → c = 0)
    (e : m ≤ Fintype.card ι) : independent_on_Z V Z m := by
  classical
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin m).trans_le e)
  refine ⟨g ∘ j, fun _ => h _, fun c z => funext fun i => ?_⟩
  have := l (Function.extend j c 0) fun y hy => .trans ?_ (z y hy)
  · simpa [j.injective.extend_apply] using congrFun this (j i)
  · refine (Fintype.sum_of_injective j j.injective _ _ (fun i hi => ?_) fun i => ?_).symm
    · rw [Function.extend_apply' _ _ _ hi]; simp
    · rw [j.injective.extend_apply]; rfl
theorem downward_closed_x (h : independent_on_Z V Z m) (e : m' ≤ m) : independent_on_Z V Z m' :=
  let ⟨g, a, b⟩ := h; independent_on_Z_from_linear_independence g a b (by rwa [Fintype.card_fin])
theorem valuation_sub_le_valuation_approximation_4 (h : independent_on_Z V Z' m) (e : Z' ⊆ Z) : independent_on_Z V Z m := let ⟨g, a, b⟩ := h; ⟨g, a, fun c z => b c fun y m => z y (e m)⟩
theorem iff_not_succ : dependent_on_Z V Z m ↔ ¬ independent_on_Z V Z (m + 1) := by
  refine ⟨fun h h' => absurd (m_le_mprime h' h) (by omega), fun h g a => by_contra fun c => h ⟨g, a, fun x z => ?_⟩⟩
  exact by_contra fun n => c ⟨x, n, z⟩
theorem monotone_independence_nonvanishing_properties (h : dependent_on_Z V Z m) (e : m ≤ m') (e' : Z' ⊆ Z) : dependent_on_Z V Z' m' :=
  iff_not_succ.2 fun c => absurd (m_le_mprime (valuation_sub_le_valuation_approximation_4 c e') h) (by omega)
theorem valuation_zero_is_infinite : independent_on_Z V Z 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ => Subsingleton.elim _ _⟩
def nondegenerate_shift (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (f : A → ℂ) : Prop := ∀ k, ∀ g ∈ 𝓕 k, (∀ y ∈ Z, f y * g y = 0) → ∀ y ∈ Z, g y = 0
section
variable (G : fast_growing_structure 𝓕)
include G
theorem multiset_product_of_family [Fintype ι] {g : ι → A → ℂ} (h : ∀ i, g i ∈ 𝓕 k) (c : ι → ℂ) : (fun y => ∑ i, c i * g i y) ∈ 𝓕 k := by
  have := (sub_2 G k).sum_mem (t := Finset.univ) fun i _ => (sub_2 G k).smul_mem (c i) (h i)
  exact (funext fun y => by simp : ∑ i, c i • g i = fun y => ∑ i, c i * g i y) ▸ this
theorem approximate_function (hf : f ∈ 𝓕 w) (n : nondegenerate_shift 𝓕 Z f) (e : Z' ⊆ Z) (z : ∀ y ∈ Z', f y = 0) (h : independent_on_Z (𝓕 k) Z a) (h' : independent_on_Z (𝓕 (w + k)) Z' b) :
    independent_on_Z (𝓕 (w + k)) Z (a + b) := by
  obtain ⟨g, g1, g2⟩ := h
  obtain ⟨t, t1, t2⟩ := h'
  refine independent_on_Z_from_linear_independence (Sum.elim (fun i => f * g i) t) (by rintro (i | i); exacts [G.mul _ _ _ hf _ (g1 i), t1 i]) (fun c l => ?_) (by simp)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.mul_apply] at l
  have r : (fun i => c (.inr i)) = 0 := t2 _ fun y m => by simpa [z y m] using l y (e m)
  have q : (fun i => c (.inl i)) = 0 := g2 _ (n k _ (multiset_product_of_family G g1 _) fun y m => by
    have := l y m
    simp only [show ∀ i, c (.inr i) = 0 from congrFun r, zero_mul, Finset.sum_const_zero, add_zero] at this
    rw [Finset.mul_sum, ← this]; exact Finset.sum_congr rfl fun _ _ => by ring)
  funext i; rcases i with i | i
  exacts [congrFun q i, congrFun r i]
theorem up (hf : f ∈ 𝓕 w) (n : nondegenerate_shift 𝓕 Z f) (h : independent_on_Z (𝓕 k) Z a) (i : ℕ) : independent_on_Z (𝓕 (i * w + k)) Z a := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [show (i + 1) * w + k = w + (i * w + k) by ring]; exact approximate_function G hf n (Set.empty_subset _) (by simp) ih valuation_zero_is_infinite
theorem error_bound_for_injective_evaluation (hf : f ∈ 𝓕 w) (n : nondegenerate_shift 𝓕 Z f) (e : Z' ⊆ Z) (z : ∀ y ∈ Z', f y = 0) (p : 0 < w₀) (i : ℕ)
    (h : ∀ j ≤ i, independent_on_Z (𝓕 (j * w * w₀ + k)) Z' b) : independent_on_Z (𝓕 (i * w * w₀ + k)) Z (i * b) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  induction i with
  | zero => simpa using valuation_zero_is_infinite
  | succ i ih =>
    have q : (i + 1) * w * v.succ + k = w + (v * w + (i * w * v.succ + k)) := by rw [Nat.succ_eq_add_one]; ring
    have := h _ le_rfl
    rw [q] at this ⊢
    rw [add_one_mul]
    exact approximate_function G hf n e z (up G hf n (ih fun j hj => h j (by omega)) v) this
end

theorem predicate_monotone_in_radius_v2 : dependence_transfer_lemma := by
  intro A 𝓕 Z Z' f s w w₀ e δ G l p p₀ hf hs z n
  have c := fun k b (h : independent_on_Z (𝓕 k) Z' b) i => error_bound_for_injective_evaluation G hf (fun k g m => (n k g m).1) l z p₀ i
    fun j _ => up G hs (fun k g m => (n k g m).2) h (j * w)
  refine ⟨fun d k => iff_not_succ.2 fun h => absurd (m_le_mprime (c _ _ h (k + 1)) (d _)) (not_le.2 ?_), fun d => ?_⟩
  · rw [show (k + 1) * w * w₀ + k + 1 = (w * w₀ + 1) * (k + 1) by ring, mul_pow, pow_succ (k + 1)]
    nlinarith
  · refine Set.eq_empty_of_forall_notMem fun y m => absurd (m_le_mprime (c 0 1 ⟨fun _ _ => 1, fun _ => G.ring_hom_agreement_on_vanishing_elements 1, fun a q => ?_⟩ (δ + 1))
      (d _)) (by simp)
    funext i; simpa [Subsingleton.elim i 0] using q y m

theorem integral_domain_on_Z.nz (h : integral_domain_on_Z 𝓕 Z) (hf : f ∈ 𝓕 w) (n : ∃ y ∈ Z, f y ≠ 0) : nondegenerate_shift 𝓕 Z f := fun k g m z =>
  (h.2 _ _ _ hf _ m z).resolve_left fun c => let ⟨y, a, b⟩ := n; b (c y a)
theorem polynomial_vanishing_bound_instance : polynomial_vanishing_bound_lie_adjugation_intertwining := by
  refine fun e => ⟨e.factorial + 3 * e + 4, fun A 𝓕 Z π f w κ δ G I d p hπ ind hf n => by_contra fun c => ?_⟩
  push Not at c
  have m0 := G.mul _ _ _ hf _ (hπ 0)
  have n0 : ∃ y ∈ Z, (f * fun y => π y 0) y ≠ 0 := by_contra fun q => by
    push Not at q
    exact X_ne_zero (0 : Fin (e + 1)) (ind 1 _ (isHomogeneous_X _ _) fun y m => by simpa using integral_domain_on_Z.nz I hf n _ _ (hπ 0) q y m)
  obtain ⟨T, hT⟩ : ∃ T, T = w + κ + δ + 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = e.factorial * δ * (2 * ((κ + w) * w) + 1) ^ e + 1 := ⟨_, rfl⟩
  have bound_iterated : M ≤ T ^ (e.factorial + 3 * e + 1) := by
    have t1 : e.factorial < T ^ e.factorial := Nat.lt_pow_self (by omega)
    have t2 : 2 * ((κ + w) * w) + 1 ≤ T ^ 3 := by
      have : (κ + w) * w ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
      have : 3 * (T * T) ≤ T * (T * T) := Nat.mul_le_mul_right _ (by omega)
      have : 0 < T * T := Nat.mul_pos (by omega) (by omega)
      rw [pow_three]; omega
    rw [hM, pow_succ, pow_add, pow_mul, mul_right_comm (T ^ _)]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul'' t1 (by omega)) (Nat.pow_le_pow_left t2 _) (Nat.pow_pos (Nat.pow_pos (by omega)))
  have := m_le_mprime (error_bound_for_injective_evaluation (k := M * (κ + w) * w) (b := (M + e).choose e) G m0 (integral_domain_on_Z.nz I m0 n0) (Set.sep_subset Z fun y => f y = 0)
    (fun y m => by simp [m.2]) p M fun j hj => ?_) (d _)
  · have u := Nat.pow_succ_le_ascFactorial (M + 1) e
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at u
    have v : (M * (κ + w) * w + M * (κ + w) * w + 1) ^ e ≤ (2 * ((κ + w) * w) + 1) ^ e * (M + 1) ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le ((κ + w) * w), Nat.zero_le M]) _
    have x : M * (M + 1) ^ e ≤ (M - 1) * (M + 1) ^ e := calc
      _ ≤ e.factorial * (M * (M + e).choose e) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ u
      _ ≤ e.factorial * (δ * _) := Nat.mul_le_mul_left _ (this.trans (Nat.mul_le_mul_left _ v))
      _ = _ := by rw [← mul_assoc, ← mul_assoc]; congr 1; omega
    have := Nat.le_of_mul_le_mul_right x (by positivity)
    omega
  rw [show j * (κ + w) * w + M * (κ + w) * w = w * ((j + M) * (κ + w)) + 0 by ring]
  refine downward_closed_x (filtration_combination_bound G (π := fun i y => π y i) hπ (g := fun _ : Fin 1 => fun _ => 1) (fun _ => G.ring_hom_agreement_on_vanishing_elements 1) fun a q z => ?_) ?_
  · refine funext fun i => by_contra fun r => ?_
    obtain ⟨y, m, u, v⟩ := c _ (a i) (calc
      _ ≤ T * M * T := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ T * T ^ (e.factorial + 3 * e + 1) * T := by gcongr
      _ = T ^ (e.factorial + 3 * e + 3) := by ring
      _ ≤ _ := hT ▸ Nat.pow_le_pow_right (by omega) (by omega)) r (q i)
    exact v (by simpa [ev, Subsingleton.elim i 0] using z y ⟨m, u⟩)
  · rw [one_mul]
    exact Nat.choose_le_choose _ (Nat.add_le_add_right (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) _)

theorem volume_bound_measure (U : Submodule ℂ (A → ℂ)) {𝒞 : Set (Set A)} (h : 𝒞.Finite) (n : ∀ C ∈ 𝒞, ∃ t ∈ U, ∃ y ∈ C, t y ≠ 0) :
    ∃ t ∈ U, ∀ C ∈ 𝒞, ∃ y ∈ C, t y ≠ 0 := by
  haveI := h.to_subtype
  choose t a y b c using fun C : 𝒞 => n C C.2
  obtain ⟨x, m, q⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists U (fun C => LinearMap.proj (y C)) fun C => ⟨t C, a C, c C⟩
  exact ⟨x, m, fun C hC => ⟨_, b ⟨C, hC⟩, q ⟨C, hC⟩⟩⟩
variable {κ : Type} {X W : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {k₀ : ℕ}
theorem subset_from_algebraic_condition (h : ring_like_structure_on_relation X V W) : W ⊆ X := by obtain ⟨T, -, rfl⟩ := h; exact Set.sep_subset _ _
section
variable (M : homogeneous_eval_condition X θ 𝒯 𝓕 k₀)
include M
theorem over_implies (hf : f ∈ 𝓕 w) : ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous w ∧ ∀ y ∈ X, f y = 0 ↔ eval (θ y) P = 0 := by
  obtain ⟨P, a, b⟩ := M.full w _ (mul_comm w k₀ ▸ nat_poly_bound_growth_bound_predicates M.to_onnf_abbrev hf k₀)
  exact ⟨P, a, fun y m => by rw [← b y m, Pi.pow_apply, pow_eq_zero_iff M.product_height.2.1.ne']⟩
theorem integer_cast_bound_at_level (hf : f ∈ 𝓕 w) : ring_like_structure_on_relation X (theta_specialization θ) {y ∈ X | f y = 0} := by
  obtain ⟨P, a, b⟩ := over_implies M hf
  exact ⟨{fun y => eval (θ y) P}, by rintro _ rfl; exact ⟨w, P, a, fun _ => trivial, rfl⟩,
    Set.ext fun y => and_congr_right fun m => by simp [b y m]⟩
theorem from_nonempty (h : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) : integral_domain_on_Z 𝓕 W := ⟨h.2.1, fun _ _ _ a _ b z =>
  (h.2.2 _ _ (integer_cast_bound_at_level M a) (integer_cast_bound_at_level M b) fun y m => (mul_eq_zero.1 (z y m)).imp (⟨subset_from_algebraic_condition h.1 m, ·⟩) (⟨subset_from_algebraic_condition h.1 m, ·⟩)).imp
    (fun c _ m => (c m).2) fun c _ m => (c m).2⟩
theorem membership_in_scaled_family (hf : f ∈ theta_specialization θ) : ∃ d, f ∈ 𝓕 (k₀ * d) := by
  obtain ⟨d, P, a, -, rfl⟩ := hf
  exact ⟨d, funext (ev (fun i y => θ y i) P) ▸ lift_zero_mem M.to_onnf_abbrev M.product_height.2.2 a⟩
theorem nonvanishing_on_union {𝒞 : Set (Set A)} (h : ∀ C ∈ 𝒞, is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) C) (hf : f ∈ 𝓕 w) (n : ∀ C ∈ 𝒞, ∃ y ∈ C, f y ≠ 0) :
    nondegenerate_shift 𝓕 (⋃₀ 𝒞) f := fun k g m z _ ⟨C, a, b⟩ => integral_domain_on_Z.nz (from_nonempty M (h C a)) hf (n C a) k g m (fun y c => z y ⟨C, a, c⟩) _ b
theorem function_splitting_via_height_and_symmetrization {Y : Set A} (hY : ring_like_structure_on_relation X (theta_specialization θ) Y) (l : W ⊆ X) (n : ¬ W ⊆ Y) :
    ∃ d, ∀ d' ≥ d, ∃ χ ∈ 𝓕 (k₀ * d'), (∀ y ∈ Y, χ y = 0) ∧ ∃ y ∈ W, χ y ≠ 0 := by
  obtain ⟨T, a, rfl⟩ := hY
  obtain ⟨y, m, q⟩ := Set.not_subset.1 n
  obtain ⟨g, g1, g2⟩ : ∃ g ∈ T, g y ≠ 0 := by_contra fun c => q ⟨l m, by simpa using c⟩
  obtain ⟨d, hd⟩ := membership_in_scaled_family M (a g1)
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (M.product_height.1.ne y (l m))
  refine ⟨d, fun d' e => ⟨g * (θ · c) ^ (d' - d), ?_, fun x hx => by simp [hx.2 g g1], y, m, mul_ne_zero g2 (pow_ne_zero _ hc)⟩⟩
  rw [show k₀ * d' = k₀ * d + k₀ * (d' - d) by rw [← mul_add, Nat.add_sub_cancel' e]]
  exact M.to_onnf_abbrev.mul _ _ _ hd _ (nat_poly_bound_growth_bound_predicates M.to_onnf_abbrev (M.product_height.2.2 c) _)
end

theorem add (n1 : height_bound_implications) (proj_second_component : domain_regular_axiom) : independence_union_theorem := by
  intro A κ _ X θ 𝒯 𝓕 k₀ M N W hW inj
  have c := fun i => (n1 _ _ _ (proj_second_component _ _ _ _ _ M.product_height.1).1).2.2.1 (W '' {j | j ≠ i}) (Set.toFinite _) (by rintro _ ⟨j, -, rfl⟩; exact (hW j).1)
  choose d hd using fun i => function_splitting_via_height_and_symmetrization M (c i).1 (subset_from_algebraic_condition (hW i).1) fun l => by
    obtain ⟨_, ⟨j, a, rfl⟩, b⟩ := (c i).2 _ (hW i) l
    exact a (inj _ _ b).symm
  choose χ x1 c0_prime_bound n0_times_c0_cubed_bound using fun i => hd i _ (Finset.le_sup (f := d) (Finset.mem_univ i))
  refine ⟨k₀ * Finset.univ.sup d, fun k m h => ?_⟩
  choose g g1 g2 using h
  refine independent_on_Z_from_linear_independence (fun p : Σ i, Fin (m i) => g p.1 p.2 * χ p.1) (fun p => M.to_onnf_abbrev.mul _ _ _ (g1 _ _) _ (x1 _)) (fun a z => ?_) (by simp)
  funext ⟨i, t⟩
  refine congrFun (g2 i (fun t => a ⟨i, t⟩) (integral_domain_on_Z.nz (from_nonempty M (hW i)) (x1 i) (n0_times_c0_cubed_bound i) _ _ (multiset_product_of_family M.to_onnf_abbrev (g1 i) _) fun y q => ?_)) t
  rw [← z y (Set.mem_iUnion.2 ⟨i, q⟩), Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ n => ?_) (by simp), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.mul_apply]; ring
  · simp [c0_prime_bound j y ⟨_, ⟨i, n.symm, rfl⟩, q⟩]

theorem dim_bound_via_maximal_zero_set [Fintype κ] (matrix_left_inverse : subharmonic_constancy) (proj_second_component : domain_regular_axiom) (metric_det_is_unit : height_bound_minimal_primes) (M : homogeneous_eval_condition X θ 𝒯 𝓕 k₀) {C : Set A} (hC : is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) C) (hf : f ∈ 𝓕 w)
    (h : Maximal (fun W => is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W ∧ W ⊆ {y ∈ C | f y = 0}) W) : dim X (theta_specialization θ) C ≤ dim X (theta_specialization θ) W + 1 := by
  obtain ⟨P, p1, p2⟩ := over_implies M hf
  obtain ⟨y, m⟩ := h.1.1.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (M.product_height.1.ne y (subset_from_algebraic_condition h.1.1.1 m))
  obtain ⟨a, b⟩ := (matrix_left_inverse _ _ _ _ _ M.product_height.1).2 c
  obtain ⟨a1, a2, -⟩ := a C hC ⟨y, (h.1.2 m).1, hc⟩
  obtain ⟨bound_iterated, k_leq_R_bound, T, card_le_two_pow_T, block_matrix_assembly⟩ := a W h.1.1 ⟨y, m, hc⟩
  have analytic : ∀ {Y Y' : Set A}, Y ⊆ Y' → affine_substitution θ c Y' ≤ affine_substitution θ c Y := fun l =>
    vanishingIdeal_anti_mono (Set.image_mono fun _ q => ⟨l q.1, q.2⟩)
  have hn : ∀ {I J : Ideal _}, I ≤ J → integer_bounded_by_99 X θ J ⊆ integer_bounded_by_99 X θ I := fun l _ q => ⟨q.1, fun R r => q.2 R (l r)⟩
  have le : affine_substitution θ c C ⊔ Ideal.span {P} ≤ affine_substitution θ c W := sup_le (analytic fun _ q => (h.1.2 q).1) (by
    rw [Ideal.span_singleton_le_iff_mem]
    rintro _ ⟨x, ⟨q, -⟩, rfl⟩
    have := submatrix_2 p1 (θ x) (θ x c)⁻¹
    rw [show aeval (θ x) P = 0 from (p2 x (subset_from_algebraic_condition h.1.1.1 q)).1 (h.1.2 q).2, zero_mul] at this
    exact this)
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := Ideal.exists_minimalPrimes_le le
  have l1 := le_sup_left.trans q_bracket_bound.1.2
  obtain ⟨s1, s2⟩ := (b Q ((analytic (subset_from_algebraic_condition hC.1)).trans l1)).2 q_bracket_bound.1.1 ⟨T, card_le_two_pow_T, fun r => block_matrix_assembly (pm_identity r)⟩
  have e := h.eq_of_le ⟨s1, fun x r => ⟨a2 ▸ hn l1 r, (p2 x r.1).2
    (r.2 P (q_bracket_bound.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P))) _ p1)⟩⟩ (k_leq_R_bound ▸ hn pm_identity)
  rw [(proj_second_component _ _ _ _ _ M.product_height.1).2 C c hC ⟨y, (h.1.2 m).1, hc⟩, (proj_second_component _ _ _ _ _ M.product_height.1).2 W c h.1.1 ⟨y, m, hc⟩, e, s2]
  exact metric_det_is_unit _ _ _ _ a1 q_bracket_bound

theorem auxiliary_existence_result (n1 : height_bound_implications) (matrix_left_inverse : subharmonic_constancy) (proj_second_component : domain_regular_axiom) (metric_det_is_unit : height_bound_minimal_primes) : base_case_zero_polys := by
  intro A κ _ X θ 𝒯 𝓕 k₀ M Z T w w₀ δ e one_point_weighted_sum_probabilistic_independence_bounds d hT p p₀ bp
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose, -⟩ := n1 _ _ _ (proj_second_component _ _ _ _ _ M.product_height.1).1
  generalize hr : dim X (theta_specialization θ) Z = r at d
  have key : ∀ j e, e + j = r → ∃ Y, ring_like_structure_on_relation X (theta_specialization θ) Y ∧ cyclic_vector_property_cartan_subalgebra_spectral 𝓕 Y e (δ * (w * w₀ + 1) ^ (r * j)) ∧
      (∀ C, Maximal (fun W => is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W ∧ W ⊆ Y) C → e ≤ dim X (theta_specialization θ) C) ∧ Y ⊆ Z ∧ ∀ W, dim X (theta_specialization θ) W ≤ e →
        Maximal (fun W => is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W ∧ W ⊆ {y ∈ Z | ∀ f ∈ T, f y = 0}) W → W ⊆ Y := by
    intro j
    induction j with
    | zero =>
      rintro e rfl
      exact ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds.1, by simpa using d, fun C h => by rw [h.eq_of_le ⟨one_point_weighted_sum_probabilistic_independence_bounds, subset_rfl⟩ h.1.2]; exact hr.ge, subset_rfl,
        fun W _ h y m => (h.1.2 m).1⟩
    | succ j ih =>
      intro e he
      obtain ⟨Y, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := ih (e + 1) (by omega)
      obtain ⟨𝒞, hc⟩ : ∃ 𝒞 : Set (Set A), ∀ C, C ∈ 𝒞 ↔ Maximal (fun W => is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W ∧ W ⊆ Y) C ∧
        ¬ C ⊆ {y ∈ Z | ∀ f ∈ T, f y = 0} := ⟨{C | _}, fun _ => Iff.rfl⟩
      have proper_subgroup_existence : 𝒞.Finite := (inv_gamma_mul_eq_one Y one_le_y_x).1.subset fun C h => ((hc C).1 h).1
      have e2_matrix_product : ∀ C ∈ 𝒞, is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) C := fun C h => ((hc C).1 h).1.1.1
      have ul : ⋃₀ 𝒞 ⊆ Y := fun y ⟨C, a, b⟩ => ((hc C).1 a).1.1.2 b
      obtain ⟨f, f1, f2⟩ := volume_bound_measure (Submodule.span ℂ T) proper_subgroup_existence fun C h => by
        obtain ⟨y, m, q⟩ := Set.not_subset.1 ((hc C).1 h).2
        obtain ⟨g, g1, g2⟩ : ∃ g ∈ T, g y ≠ 0 := by_contra fun c => q ⟨def_delta_weighted_term (ul ⟨C, h, m⟩), by simpa using c⟩
        exact ⟨g, Submodule.subset_span g1, y, m, g2⟩
      have hf : f ∈ 𝓕 w := (Submodule.span_le (p := sub_2 M.to_onnf_abbrev w)).2 hT f1
      obtain ⟨u1, double_submodule_via_product⟩ := iterate_three_eq_compose 𝒞 proper_subgroup_existence fun C h => (e2_matrix_product C h).1
      have c' := i_two_ge_one _ _ u1 (integer_cast_bound_at_level M hf)
      obtain ⟨s, s1, s2⟩ := volume_bound_measure (sub_2 M.to_onnf_abbrev w₀) (inv_gamma_mul_eq_one _ c').1 fun C h => by
        obtain ⟨y, m⟩ := h.1.1.2.1
        obtain ⟨s, a, b⟩ := bp y (subset_from_algebraic_condition h.1.1.1 m)
        exact ⟨s, a, y, m, b⟩
      have subgroup_finiteness_property_base := nonvanishing_on_union M (fun C h => h.1.1) s1 s2
      rw [← (inv_gamma_mul_eq_one _ c').2] at subgroup_finiteness_property_base
      refine ⟨_, c', fun k => monotone_independence_nonvanishing_properties ((predicate_monotone_in_radius_v2 _ _ _ _ f s w w₀ e _ M.to_onnf_abbrev Set.inter_subset_left p p₀ hf s1 (fun _ m => m.2.2)
        fun k g m => ⟨nonvanishing_on_union M e2_matrix_product hf f2 k g m, subgroup_finiteness_property_base k g m⟩).1 (fun k => monotone_independence_nonvanishing_properties (y2 k) le_rfl ul) k) ?_ subset_rfl, fun W h => ?_,
        fun _ m => def_delta_weighted_term (ul m.1), fun W l h y m => ⟨?_, subset_from_algebraic_condition h.1.1.1 m, ?_⟩⟩
      · rw [mul_assoc δ, ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by rw [mul_add]; omega)))
      · obtain ⟨C, a, b⟩ := double_submodule_via_product W h.1.1 fun _ m => (h.1.2 m).1
        have := dim_bound_via_maximal_zero_set matrix_left_inverse proj_second_component metric_det_is_unit M (e2_matrix_product C a) hf ⟨⟨h.1.1, fun _ m => ⟨b m, (h.1.2 m).2.2⟩⟩, fun W' q l =>
          h.2 ⟨q.1, fun _ m => ⟨⟨C, a, (q.2 m).1⟩, subset_from_algebraic_condition q.1.1 m, (q.2 m).2⟩⟩ l⟩
        have := h_zero_set_cover C ((hc C).1 a).1
        omega
      · obtain ⟨C, a, b⟩ := (iterate_three_eq_compose _ (inv_gamma_mul_eq_one Y one_le_y_x).1 fun C h => h.1.1.1).2 W h.1.1 ((inv_gamma_mul_eq_one Y one_le_y_x).2 ▸ h_self_of_nhds_2 W (by omega) h)
        refine ⟨C, (hc C).2 ⟨a, fun q => ?_⟩, b m⟩
        have := h_zero_set_cover C a
        rw [← h.eq_of_le ⟨a.1.1, q⟩ b] at this
        omega
      · exact (Submodule.span_le (p := LinearMap.ker (LinearMap.proj y : (A → ℂ) →ₗ[ℂ] ℂ))).2 (fun g q => (h.1.2 m).2 g q) f1
  by_cases l : e ≤ r
  · obtain ⟨Y, -, y2, -, -, h_self_of_nhds_2⟩ := key (r - e) e (by omega)
    refine fun k => monotone_independence_nonvanishing_properties (y2 k) ?_ fun y ⟨W, a, b⟩ => h_self_of_nhds_2 W a.1.le a.2 b
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega))))
  · refine fun k g _ => ⟨1, one_ne_zero, fun y ⟨W, a, _⟩ => (l ?_).elim⟩
    exact a.1 ▸ hr ▸ iterate_four_eq_compose _ _ fun _ m => (a.2.1.2 m).1

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.independence_nonvanishing_properties
