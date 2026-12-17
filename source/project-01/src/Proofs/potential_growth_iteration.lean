import Proofs.ideal_rank_axioms
import Proofs.measure_filter_approximation
import Proofs.canonical_measure_varieties
import Proofs.prime_ideal_big_o_bounds

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.dynamical_ideal_iteration
open MvPolynomial MeasureTheory Filter Topology analytic_box_measure_dynamics.A reduction_valuation_roth
open scoped ENNReal BoundedContinuousFunction

theorem decode_index (r : ℕ) : ∃ (ν : Measure (Fin r → ℂ)) (c : ℝ), reduction_structure_residue_map_module_structure ν c := by
  let S : Set (Fin r → ℂ) := Set.univ.pi fun _ => {t | 1 < ‖t‖ ∧ ‖t‖ < 2}
  have o : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have b : volume S ≠ ⊤ := ((measure_mono fun t h => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2
    fun i => (h i trivial).2.le)).trans_lt (measure_closedBall_lt_top (x := 0) (r := 2))).ne
  have n : volume S ≠ 0 := (o.measure_pos _ ⟨fun _ => 3 / 2, fun _ _ => by norm_num⟩).ne'
  have pr := ProbabilityTheory.cond_isProbabilityMeasure_of_finite n b
  refine ⟨ProbabilityTheory.cond volume S, r, pr, ProbabilityTheory.cond_absolutelyContinuous, fun θ h => ?_, ?_, Nat.cast_nonneg _⟩
  · have m : MeasurePreserving (θ * ·) volume volume := volume_preserving_pi fun i =>
      (rotation ⟨θ i, mem_sphere_zero_iff_norm.2 (h i)⟩).measurePreserving
    have e : (θ * ·) ⁻¹' S = S := by ext t; simp [S, h]
    have := (m.restrict_preimage o.measurableSet).map_eq
    rw [e] at this
    rw [ProbabilityTheory.cond, Measure.map_smul, this]
    exact m.measurable.aemeasurable
  · refine (lintegral_mono_ae (g := fun _ => .ofReal r) ?_).trans (by simp)
    filter_upwards [ProbabilityTheory.ae_cond_mem o.measurableSet] with t ht
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
    have := ht i trivial
    rw [abs_of_nonneg (Real.log_nonneg this.1.le)]
    exact (Real.log_le_sub_one_of_pos (by linarith [this.1])).trans (by linarith [this.2])

variable {ι : Type}
theorem eval_smul_homogeneous_height_chain_conjectures {P : place_type_measure_minkowski_constructions ι} {m : ℕ} (h : P.IsHomogeneous m) (c : ℂ) (x : ι → ℂ) : eval (c • x) P = c ^ m * eval x P := by
  have := prime_ideal_separation_and_growth_bounds.hom h c x
  rwa [mul_comm, show (fun i => x i * c) = c • x from funext fun i => mul_comm _ _] at this
theorem small {d : ℕ} (hd : 2 ≤ d) {a c : ℝ} (h : ∀ l, (d : ℝ) ^ l * a ≤ c) : a ≤ 0 := le_of_not_gt fun a0 => by
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (c / a) (show (1 : ℝ) < d by exact_mod_cast hd)
  exact (h l).not_gt ((div_lt_iff₀ a0).1 hl)

section cn
variable {d : ℕ} (A : mass_structure) (C : homogeneous_dynamical_system d) {x : C.κ → ℂ}
theorem iterate_ev_preserves_j_and_nonzero (m : x ∈ zero_set_of_ideal C.J) (n : x ≠ 0) (l : ℕ) : (ev C.F)^[l] x ∈ zero_set_of_ideal C.J ∧ (ev C.F)^[l] x ≠ 0 := by
  induction l with
  | zero => exact ⟨m, n⟩
  | succ l h => rw [Function.iterate_succ_apply']; exact ⟨C.maps h.1, fun z => h.2 (C.nz _ h.1 z)⟩
theorem iterate_ev_scaling (c : ℂ) (l : ℕ) : (ev C.F)^[l] (c • x) = c ^ d ^ l • (ev C.F)^[l] x := by
  induction l with
  | zero => simp
  | succ l h =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, pow_succ d, pow_mul]
    exact funext fun k => eval_smul_homogeneous_height_chain_conjectures (C.hom k) (c ^ d ^ l) ((ev C.F)^[l] x)
theorem potential_scale_invariant (h0 : height_axiom_system_complex_height_admissible_measure) (m : x ∈ zero_set_of_ideal C.J) (n : x ≠ 0) {c : ℂ} (c0 : c ≠ 0) : place_product_bound A C (c • x) = place_product_bound A C x := by
  unfold place_product_bound
  congr 1
  funext l
  rw [iterate_ev_scaling, (h0 A.toadmissible_data_complex_height_admissible_measure _ Unit _ (iterate_ev_preserves_j_and_nonzero C m n l).2).2.2.1 _ (pow_ne_zero _ c0)]
theorem potential_nonneg (h0 : height_axiom_system_complex_height_admissible_measure) (h : theta_submodule) (hd : 2 ≤ d) (m : x ∈ zero_set_of_ideal C.J) (n : x ≠ 0) : 0 ≤ place_product_bound A C x := by
  obtain ⟨c, hc⟩ := (h d C hd).1 A
  refine neg_nonpos.1 (small hd (c := c) fun l => ?_)
  linarith [(abs_le.1 ((hc x m n).1 l)).2, (h0 A.toadmissible_data_complex_height_admissible_measure _ Unit _ (iterate_ev_preserves_j_and_nonzero C m n l).2).2.1]
theorem potential_grows_by_d_k (h : theta_submodule) (hd : 2 ≤ d) (m : x ∈ zero_set_of_ideal C.J) (n : x ≠ 0) (k : ℕ) : place_product_bound A C ((ev C.F)^[k] x) = d ^ k * place_product_bound A C x := by
  obtain ⟨c, hc⟩ := (h d C hd).1 A
  have e : ∀ l, |(d : ℝ) ^ l * (place_product_bound A C ((ev C.F)^[k] x) - d ^ k * place_product_bound A C x)| ≤ 2 * c := fun l => by
    have h1 := abs_le.1 ((hc x m n).1 (l + k))
    have h2 := abs_le.1 ((hc _ (iterate_ev_preserves_j_and_nonzero C m n k).1 (iterate_ev_preserves_j_and_nonzero C m n k).2).1 l)
    rw [Function.iterate_add_apply, pow_add] at h1
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (small hd (c := 2 * c) fun l => ?_))
  simpa [abs_mul] using e l
abbrev Q_a_le_J (p : Ideal (place_type_measure_minkowski_constructions C.κ)) := sum_is_type_fn A p (fun _ : Unit => C) fun _ => X
theorem ev_X_eq : ev (X : ι → place_type_measure_minkowski_constructions ι) = id := by ext x k; simp [ev]
theorem ideal_filter_intersection (p : Ideal (place_type_measure_minkowski_constructions C.κ)) : Q_a_le_J A C p = gen p ⊓ Filter.comap (place_product_bound A C) (𝓝 0) := by simp [Q_a_le_J, sum_is_type_fn, ev_X_eq]
theorem nebot_iff_vanishing_on_gen (p : Ideal (place_type_measure_minkowski_constructions C.κ)) : (Q_a_le_J A C p).NeBot ↔ ∀ ε > 0, ∃ᶠ x in gen p, |place_product_bound A C x| < ε := by
  rw [ideal_filter_intersection, inf_comm, (Metric.nhds_basis_ball.comap _).inf_neBot_iff]
  simp only [frequently_iff]
  exact forall₂_congr fun ε _ => forall₂_congr fun s _ => exists_congr fun x => by simp [and_comm]
end cn

theorem gen_mem_span {p : Ideal (place_type_measure_minkowski_constructions ι)} {g : place_type_measure_minkowski_constructions ι} (h : g ∉ p) : ∀ᶠ x in gen p, x ∈ zero_set_of_ideal p ∧ eval x g ≠ 0 :=
  mem_iInf_of_mem g (mem_iInf_of_mem h (mem_principal_self _))
def iterated_bind_one (F : ι → place_type_measure_minkowski_constructions ι) (n : ℕ) (k : ι) : place_type_measure_minkowski_constructions ι := (bind₁ F)^[n] (X k)
theorem iterated_bind_one_apply (F : ι → place_type_measure_minkowski_constructions ι) (n : ℕ) (P : place_type_measure_minkowski_constructions ι) : bind₁ (iterated_bind_one F n) P = (bind₁ F)^[n] P := by
  rw [← AlgHom.coe_pow]
  exact DFunLike.congr_fun (algHom_ext fun k => by rw [bind₁_X_right, AlgHom.coe_pow]; rfl) P
theorem iterated_comap_bind_one (F : ι → place_type_measure_minkowski_constructions ι) (n : ℕ) (p : Ideal (place_type_measure_minkowski_constructions ι)) : (Ideal.comap (bind₁ F))^[n] p = p.comap (bind₁ (iterated_bind_one F n)) := by
  ext P
  rw [Ideal.mem_comap, iterated_bind_one_apply]
  induction n generalizing P with
  | zero => rfl
  | succ n h => rw [Function.iterate_succ_apply', Ideal.mem_comap, h, Function.iterate_succ_apply]
theorem eval_bind_one_eq_ev_compose {κ : Type} (a : κ → place_type_measure_minkowski_constructions ι) (x : ι → ℂ) (P : place_type_measure_minkowski_constructions κ) : eval x (bind₁ a P) = eval (ev a x) P := aeval_bind₁ x a P
theorem ev_iterated_bind_one (F : ι → place_type_measure_minkowski_constructions ι) (n : ℕ) (x : ι → ℂ) : ev (iterated_bind_one F n) x = (ev F)^[n] x := by
  induction n generalizing x with
  | zero => exact congrFun ev_X_eq x
  | succ n h =>
    rw [Function.iterate_succ_apply, ← h]
    funext k
    rw [ev, iterated_bind_one, Function.iterate_succ_apply', eval_bind_one_eq_ev_compose]; rfl
theorem iterated_bind_one_homogeneous_degree {F : ι → place_type_measure_minkowski_constructions ι} {d : ℕ} (h : ∀ k, (F k).IsHomogeneous d) (n : ℕ) (k : ι) : (iterated_bind_one F n k).IsHomogeneous (d ^ n) := by
  induction n with
  | zero => exact isHomogeneous_X _ _
  | succ n ih => rw [iterated_bind_one, Function.iterate_succ_apply', pow_succ']; exact ih.aeval F h
theorem comap_preserves_homogeneous_ideal {κ : Type} {a : κ → place_type_measure_minkowski_constructions ι} {e : ℕ} (e0 : 0 < e) (h : ∀ k, (a k).IsHomogeneous e) {p : Ideal (place_type_measure_minkowski_constructions ι)} (hp : Hom p) :
    Hom (p.comap (bind₁ a)) := fun P m j => by
  have := hp _ m (e * j)
  have H : ∀ i, bind₁ a (homogeneousComponent i P) ∈ homogeneousSubmodule ι ℂ (e * i) := fun i => (homogeneousComponent_isHomogeneous i P).aeval a h
  rw [← sum_homogeneousComponent P, map_sum, map_sum, Finset.sum_eq_single j] at this
  · rwa [homogeneousComponent_of_mem (H j), ite_eq_left rfl] at this
  · intro i _ n
    rw [homogeneousComponent_of_mem (H i), ite_eq_right fun z => n (Nat.eq_of_mul_eq_mul_left e0 z).symm]
  · intro n
    rw [homogeneousComponent_eq_zero j P (by simpa using n), map_zero, map_zero]

abbrev fin_prod_equiv_pair (p : Ideal (place_type_measure_minkowski_constructions ι)) (o : ι) : Ideal (place_type_measure_minkowski_constructions ι) := p ⊔ .span {X o - 1}
theorem unit_condition_in_adjoined_ideal (p : Ideal (place_type_measure_minkowski_constructions ι)) (o : ι) : X o - 1 ∈ fin_prod_equiv_pair p o := Ideal.mem_sup_right (Ideal.subset_span rfl)
theorem exists_homogeneous_representative (o : ι) (P : place_type_measure_minkowski_constructions ι) : ∃ (D : ℕ) (H : place_type_measure_minkowski_constructions ι), H.IsHomogeneous D ∧ ∀ q : Ideal (place_type_measure_minkowski_constructions ι), X o - 1 ∈ q → (H ∈ q ↔ P ∈ q) := by
  obtain ⟨D, H, h, e⟩ := prime_ideal_separation_and_growth_bounds.scaled_polynomial o P
  refine ⟨D, H, h, fun q m => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, e _ _ ((Ideal.Quotient.eq.2 m).trans (map_one _))]
theorem eq_adjoined_ideal_of_homogeneous_agreement {p q : Ideal (place_type_measure_minkowski_constructions ι)} {o : ι} (hp : Hom p) (m : X o - 1 ∈ q) (h : ∀ e (P : place_type_measure_minkowski_constructions ι), P.IsHomogeneous e → (P ∈ q ↔ P ∈ p)) :
    q = fin_prod_equiv_pair p o := by
  refine le_antisymm (fun P n => ?_) (sup_le (fun P n => ?_) ((Ideal.span_singleton_le_iff_mem _).2 m))
  · obtain ⟨D, H, hH, e⟩ := exists_homogeneous_representative o P
    exact (e _ (unit_condition_in_adjoined_ideal p o)).1 (Ideal.mem_sup_left ((h _ _ hH).1 ((e q m).2 n)))
  · rw [← sum_homogeneousComponent P]
    exact sum_mem fun j _ => (h _ _ (homogeneousComponent_isHomogeneous j P)).2 (hp P n j)
theorem homogeneous_ideal_scaling_invariance {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ι → Ω} {c : Ω} (n : c ≠ 0) {e : ℕ} {P : place_type_measure_minkowski_constructions ι} (h : P.IsHomogeneous e) :
    P ∈ witt_ideal ℂ (fun k => y k / c) ↔ P ∈ witt_ideal ℂ y := by
  simp only [witt_ideal, RingHom.mem_ker, div_eq_mul_inv]
  rw [prime_ideal_separation_and_growth_bounds.hom h, mul_eq_zero, or_iff_left (pow_ne_zero _ (inv_ne_zero n))]
theorem build_monic_poly {p : Ideal (place_type_measure_minkowski_constructions ι)} (h : p.IsPrime) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), witt_ideal ℂ y = p := by
  let f := (IsScalarTower.toAlgHom ℂ (place_type_measure_minkowski_constructions ι ⧸ p) (FractionRing (place_type_measure_minkowski_constructions ι ⧸ p))).comp (Ideal.Quotient.mkₐ ℂ p)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun P => ?_⟩
  rw [witt_ideal, RingHom.mem_ker, ← aeval_unique f]
  exact (map_eq_zero_iff _ (IsFractionRing.injective (place_type_measure_minkowski_constructions ι ⧸ p) (FractionRing (place_type_measure_minkowski_constructions ι ⧸ p)))).trans Ideal.Quotient.eq_zero_iff_mem
theorem zero_set_intersection_hyperplane (τ : is_good_transform) (p : Ideal (place_type_measure_minkowski_constructions ι)) (o : ι) : zero_set_of_ideal (map_ideal_by_equiv τ (fin_prod_equiv_pair p o)) = {x ∈ zero_set_of_ideal (map_ideal_by_equiv τ p) | x o = 1} := by
  ext x
  simp [zero_set_of_ideal, map_ideal_by_equiv, Ideal.map_sup, Ideal.map_span, witt_ideal, sub_eq_zero]
theorem prime_ideal_contains_unit_minus_generator {d : ℕ} (C : homogeneous_dynamical_system d) {q : Ideal (place_type_measure_minkowski_constructions C.κ)} (h : q.IsPrime) {o : C.κ} (m : X o - 1 ∈ q) :
    growth_param_conditions q (to_function (fun _ : Unit => C) (fun _ => X) 0) := by
  refine ⟨0, 1, 1, one_ne_zero, ?_, ⟨{1}, by simp [Submodule.one_eq_span]⟩, ?_⟩
  · rw [Submodule.one_eq_span, Ne, Submodule.span_singleton_eq_bot]; exact one_ne_zero
  rw [← Submodule.one_eq_span, one_mul, mul_one, mul_one, zero_add, pow_one]
  refine Submodule.span_mono ?_
  rintro _ ⟨_ | k, rfl⟩
  · exact ⟨fun _ => o, by simpa [to_function, regular_add_scalar] using Ideal.Quotient.eq.2 m⟩
  · exact ⟨fun _ => k, by simp [to_function, regular_add_scalar]⟩
theorem property_downward_closed_subsets {S T : Set ℕ} (l : S ⊆ T) (h : A.zero_density T) : A.zero_density S := squeeze_zero (fun _ => by positivity) (fun n =>
  div_le_div_of_nonneg_right (Nat.cast_le.2 (Set.ncard_le_ncard (Set.inter_subset_inter_left _ l) ((Set.finite_Iio n).inter_of_right _)))
    (Nat.cast_nonneg _)) h
theorem almost_everywhere_equal_measures_equivalent {A : mass_structure} {p : Ideal (place_type_measure_minkowski_constructions ι)} {𝓕 : Filter (ι → ℂ)} {μ μ' : character_to_measure_map ι} (h : vanishing_limit_condition A p 𝓕 μ) (e : ∀ᵐ τ ∂A.P, μ' τ = μ τ) :
    vanishing_limit_condition A p 𝓕 μ' := by
  refine ⟨⟨?_, fun ψ => (h.1.2.1 ψ).congr (e.mono fun τ z => by simp only [z]), fun g n => ?_⟩, fun χ ψ w => (h.2 χ ψ w).congr fun y => ?_⟩
  · filter_upwards [h.1.1, e] with τ a b using b ▸ a
  · filter_upwards [h.1.2.2 g n, e] with τ a b using b ▸ a
  · exact integral_congr_ae (e.mono fun τ z => by simp only [z])
end analytic_box_measure_dynamics.dynamical_ideal_iteration
