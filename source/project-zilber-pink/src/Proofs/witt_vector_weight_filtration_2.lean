module
public import Proofs.witt_vector_jacobian
public import Proofs.teichmuller_witt_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework.height_bound_implications.Core (matrix_system_scalar)
open bounded_height_framework.height_bound_implications.rational_point_def (local_chart_data_theta_series_lie_algebra)
open bounded_height_framework.V.four_distinct_indices.weighted_degree_ideal

private lemma evaluation_coefficient_identity_number_field_approximation_and_witt_vectors (hL : wit_jacobian_composition) (hI : wit_shift_jacobian_transfer) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : triplet_structure p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, matrix_system_scalar (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : triplet_structure p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : spanning_communicator_condition fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : weighted_homogeneous_support_condition p m (weighted_degree_weighted_degree_ideal p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (linear_combination_of_evaluations p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (index_var p m (weighted_degree_weighted_degree_ideal p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (witt_vector_from_option_sum p m (weighted_degree_weighted_degree_ideal p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := weighted_degree_weighted_degree_ideal p m I with hw
  obtain ⟨x', h_linear_map, hx0, hrel⟩ := existence_of_lift_with_congruence (m := m) hL e x u' u y w hu hxu
  obtain ⟨prod_in_weight_submodule, valuation_bound_estimate_discriminant_solution_decomposition⟩ := hI p m K Ω ι μ Q x _ x' w hA h_linear_map
  set mk := Ideal.Quotient.mk (mixed_weight_ideal p m μ Ω w) with main_conjunction_third_group_holds
  set U := witt_lift_plus_teichmuller m u (y none) with hU
  set U' : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ => m + 1) := fun l => witt_lift_plus_teichmuller m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ => m + 1 := fun l => partial_inverse_partial_sum m w ((t l).coeff 0) (y (some l)) with hT
  have h_bound_57 : U.coeff 0 = C (u.coeff 0) + coeff_polynomial m (y none) := witt_vector_ghost_coeff_zero m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [h_bound_57, map_add, coeff_polynomial_const_coeff_zero, constantCoeff_C, add_zero]
  have h_mk_eq : (Ideal.Quotient.mkₐ K (mixed_weight_ideal p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : μ => m + 1) ⧸ mixed_weight_ideal p m μ Ω w) (triplet_structure.map mk x') (triplet_structure.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [triplet_structure.map, WittVector.map_coeff]
      exact unit_in_weighted_ideal_quotient (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact unit_in_weighted_ideal_quotient (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have coeff_zero_eq : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + coeff_polynomial m (y (some l))) := by
        rw [hU', witt_vector_ghost_coeff_zero, scalar_mul_distributes_over_polynomial_map]; ring
      rw [triplet_structure.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, coeff_zero_eq, hT]
      simp only [partial_inverse_partial_sum]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-coeff_polynomial m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + coeff_polynomial m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-coeff_polynomial m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-coeff_polynomial m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (witt_poly_power_degree (by rw [map_neg, coeff_polynomial_const_coeff_zero, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [h_bound_57, show y none = fun _ => 0 from funext (hy h)]
        simp [coeff_polynomial, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, triplet_structure.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (witt_vector_from_option_sum p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (triplet_structure.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← h_mk_eq, ← eval_map_eq_ev]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (triplet_structure.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (witt_vector_from_option_sum p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (eval_map_eq_ev (Ideal.Quotient.mkₐ K (mixed_weight_ideal p m μ Ω w)) _ R).symm
      rw [h_mk_eq]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, triplet_structure.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := quotient_eq_coeff_mul_const_coeff prod_in_weight_submodule hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← valuation_bound_estimate_discriminant_solution_decomposition]
  simp only [index_var, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private def monomial_p_weight (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : spanning_communicator_condition dep) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) a

private def weight_bounded_set_number_field_approximation_and_witt_vectors (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)
    :=
  {x | ∀ a ∈ x.support, (monomial_p_weight p a : ℤ) ≤ γ}

private lemma weight_bounded_mul_closed {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hx : x ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p dep K γ) (hy : y ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p dep K δ) :
    x * y ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold monomial_p_weight at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

private lemma weight_bounded_monotone {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hx : x ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p dep K γ) (h : γ ≤ δ) : x ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p dep K δ :=
  fun a ha => (hx a ha).trans h

private lemma variable_in_weight_bounded {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : tree_node_tree_pullback_submodule dep) :
    X v ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [monomial_p_weight, Finsupp.weight_apply, Finsupp.sum_single_index]

private def graded_ideal_generator (p m : ℕ) (ζ μ K : Type) [Field K] :
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p (fun _ : ζ => m + 1) K (γ + monomial_p_weight p b)}
      add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [monomial_p_weight]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := weight_bounded_mul_closed (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : monomial_p_weight p b = monomial_p_weight p b₁ + monomial_p_weight p b₂ := by rw [← hb]; unfold monomial_p_weight; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

private lemma filtration_F_is_monotone (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (graded_ideal_generator p m ζ μ K).F :=
  fun _ _ h _ hP b => weight_bounded_monotone (hP b) (by linarith)

private lemma constant_in_filtration_number_field_approximation_and_witt_vectors {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ζ => m + 1}
    (hc : c ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p _ K γ) : (C c : main_hypotheses_bundle_automorphic_transfer_framework_2 _ fun _ : μ => m + 1) ∈ (graded_ideal_generator p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [monomial_p_weight] using hc a ha
  · simp at ha

private lemma variable_in_negative_filtration_number_field_approximation_and_witt_vectors {p m : ℕ} {ζ μ K : Type} [Field K] (v : tree_node_tree_pullback_submodule fun _ : μ => m + 1) :
    (X v : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (graded_ideal_generator p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [monomial_p_weight, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

private lemma filtration_sum_closure {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (f i)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))

private lemma ghost_component_verschiebung_property {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p m ζ μ K) (-1) m (teichm_ller_lift p (fun _ : μ => m + 1) (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := variable_in_negative_filtration_number_field_approximation_and_witt_vectors (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : tree_node_tree_pullback_submodule fun _ : μ
      => m + 1)
  simpa using this

private lemma witt_polynomial_in_filtration {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ζ => m + 1)) (c : μ → main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p _ K 2) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p m ζ μ K) 1 m (witt_lift_plus_teichmuller m a c) := by
  unfold witt_lift_plus_teichmuller
  refine valuation_weight_filtration.coeff_in_filter_scaled.add ?_ (filtration_sum_closure _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := constant_in_filtration_number_field_approximation_and_witt_vectors (μ := μ) (ha j hj)
    simpa using this
  · have h := (valuation_weight_filtration.coeff_in_filter_scaled.teichmuller_valuation (m := m) (p := p) (constant_in_filtration_number_field_approximation_and_witt_vectors (μ := μ) (hc k))).mul (ghost_component_verschiebung_property (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h

private lemma weight_grade_power_mul {S : Type} [CommRing S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

private lemma convex_combo_in_module {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ζ => m + 1} {c : μ → main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ζ => m + 1} (ht : t ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p _ K 1)
    (hc : ∀ k, c k ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p _ K 1) : partial_inverse_partial_sum m w t c ∈ (graded_ideal_generator p m ζ μ K).F 1 := by
  unfold partial_inverse_partial_sum
  have hL : coeff_polynomial m c ∈ (graded_ideal_generator p m ζ μ K).F 0 := by
    unfold coeff_polynomial
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (graded_ideal_generator p m ζ μ K).mul (constant_in_filtration_number_field_approximation_and_witt_vectors (μ := μ) (hc k))
      (variable_in_negative_filtration_number_field_approximation_and_witt_vectors (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-coeff_polynomial m c) ^ i ∈ (graded_ideal_generator p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => weight_grade_power_mul _ (AddSubgroup.neg_mem _ hL) i
  simpa using (graded_ideal_generator p m ζ μ K).mul (constant_in_filtration_number_field_approximation_and_witt_vectors (μ := μ) ht) hs

private lemma coeff_j_in_p_pow_ball {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (teichm_ller_lift p (fun _ : ζ => m + 1) K v).coeff j ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := variable_in_weight_bounded (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

private lemma coeff_zero_in_ball {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (teichm_ller_lift p (fun _ : ζ => m + 1) K v).coeff 0 ∈ weight_bounded_set_number_field_approximation_and_witt_vectors p (fun _ : ζ => m + 1) K 1 := by
  simpa using coeff_j_in_p_pow_ball (p := p) (K := K) v 0 (Nat.zero_le m)

private lemma times_p_eq_weight {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : spanning_communicator_condition fun _ : ζ => m + 1) :
    degree_2 p 1 a * (p : ℝ) ^ m = monomial_p_weight p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [degree_2, monomial_p_weight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [dvd_map, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma finsupp_weight_eq_weighted_sum {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : spanning_communicator_condition dep) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (monomial_p_weight p a : ℤ) := by
  simp only [monomial_p_weight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

private lemma bounded_coefficient_inequality_number_field_approximation_and_witt_vectors {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : spanning_communicator_condition fun _ : μ => m + 1)
    (hI : degree_2 p 1 I ≤ θ) :
    let univ := teichm_ller_lift p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (witt_vector_from_option_sum p m (weighted_degree_weighted_degree_ideal p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := filtration_F_is_monotone p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := graded_ideal_generator p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with mobius_periodicity_diff
  have hargs : ∀ z, valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (witt_vector_from_option_sum p m (weighted_degree_weighted_degree_ideal p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact witt_polynomial_in_filtration _ _ (fun j hj => coeff_j_in_p_pow_ball _ j hj)
        (fun k => weight_bounded_monotone (coeff_zero_in_ball _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          weight_bounded_set_number_field_approximation_and_witt_vectors p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := weight_bounded_mul_closed
          (coeff_zero_in_ball (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (coeff_zero_in_ball (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact witt_polynomial_in_filtration _ _ (fun j hj => coeff_j_in_p_pow_ball _ j hj) hc
    · exact valuation_weight_filtration.coeff_in_filter_scaled.teichmuller_valuation (convex_combo_in_module (coeff_zero_in_ball _) fun k => coeff_zero_in_ball _)
  have hG : ev K _ (witt_vector_from_option_sum p m (weighted_degree_weighted_degree_ideal p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_le Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine constant_in_filtration_number_field_approximation_and_witt_vectors (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [monomial_p_weight]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [finsupp_weight_eq_weighted_sum]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := times_p_eq_weight (p := p) a
      have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (monomial_p_weight p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 pm_intertwining.le
      exact_mod_cast this
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := times_p_eq_weight (p := p) a
  have h3 := times_p_eq_weight (p := p) I
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change degree_2 p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have h_coeff_eq_15 : (monomial_p_weight p a : ℝ) ≤ k * (p : ℝ) ^ m + monomial_p_weight p I := by exact_mod_cast h1
  have h4 : degree_2 p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI pm_intertwining.le
  have : degree_2 p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this pm_intertwining

theorem evaluation_identity_from_hypotheses : implication_to_evaluation_identity := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, h_intro_var_66, hR⟩ := hT
  refine ⟨_, bounded_coefficient_inequality_number_field_approximation_and_witt_vectors k θ R h_intro_var_66 I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = weighted_degree_weighted_degree_ideal p m I := hw.symm
  subst hww
  rw [evaluation_coefficient_identity_number_field_approximation_and_witt_vectors hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : main_hypotheses_bundle_automorphic_transfer_framework_2 (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have is_unit_preserved_under_ring_map : (MvPolynomial.mapAlgHom (σ := tree_node_tree_pullback_submodule fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, eval_map_eq_ev (MvPolynomial.mapAlgHom φ), is_unit_preserved_under_ring_map, witt_vector_from_option_sum_map]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := tree_node_tree_pullback_submodule fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, matrix_system_scalar (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (teichm_ller_lift p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [teichm_ller_lift, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (teichm_ller_lift p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := ev_witt_vector_from_option_sum_congr (K := K) m (weighted_degree_weighted_degree_ideal p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have height_of_finite_family_nonneg : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (teichm_ller_lift p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((teichm_ller_lift p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [height_of_finite_family_nonneg, hy0]

end bounded_height_framework.V.four_distinct_indices
