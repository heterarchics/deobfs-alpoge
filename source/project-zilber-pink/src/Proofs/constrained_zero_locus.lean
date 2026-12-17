import Proofs.analytic_derivations_independence
import Proofs.ultrafilter_analytic_limit
import Proofs.bounded_lattice_approximation_2
import Proofs.analytic_matrix_ops

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.G
open Matrix MvPolynomial Filter Topology Set almost_complex_lattice_automorphic.group_action_analytic_solution almost_complex_lattice_automorphic.bounded_lattice_approximation
open matrix_quadratic_form_bounds.F (theta_specialization proportional_entries_from affine_substitution integer_bounded_by_99)
open automorphic_forms_lie_algebra.complex_structure_analytic_matrices (matrix_entrywise_analytic_complex_structure_analytic_matrices)

theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support u]
  ring
theorem inverse_smul {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (y : A) : proportional_entries_from θ c₀ y = (θ y c₀)⁻¹ • θ y :=
  funext fun _ => div_eq_inv_mul _ _
theorem distributivity {n m : ℕ} (H : sq_matrix n ℂ) (l : Option (Fin m) × Option (Fin m) → sq_matrix n ℂ) (η : Fin m → ℂ) :
    weighted_matrix_sum (fun a => H * l a) η = H * weighted_matrix_sum l η := by simp only [weighted_matrix_sum, Finset.mul_sum, mul_smul_comm]

abbrev pure_shimura_bounds_composite_structure (κ : Type) (n m : ℕ) := (Option κ ⊕ (Option (Fin m) × Option (Fin m)) × Fin n × Fin n) ⊕ Fin m ⊕ Fin n × Fin n
def map_int_to_rat {κ R : Type} [CommRing R] {n m : ℕ} (z : pure_shimura_bounds_composite_structure κ n m → R) : sq_matrix n R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def three_way_index_sum_type {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : sq_matrix n ℂ) : Set (pure_shimura_bounds_composite_structure κ n m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ some ∈ zeroLocus ℂ I ∧ (1 - π) * map_int_to_rat z = 0 ∧ map_int_to_rat z * (of fun p q => z (.inr (.inr (p, q)))) = π}
theorem zero_locus_of_generated_ideal {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : sq_matrix n ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (pure_shimura_bounds_composite_structure κ n m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ three_way_index_sum_type m I π := by
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ some) '' I ∪ ((range fun p : Fin n × Fin n => ((1 - π).map C * map_int_to_rat X : sq_matrix n (MvPolynomial (pure_shimura_bounds_composite_structure κ n m) ℂ)) p.1 p.2) ∪
    range fun p : Fin n × Fin n => (map_int_to_rat X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : sq_matrix n (MvPolynomial (pure_shimura_bounds_composite_structure κ n m) ℂ)) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (map_int_to_rat X p q) = map_int_to_rat z p q := fun p q => by
    simp only [map_int_to_rat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (map_int_to_rat X * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr Matrix.ext_iff Matrix.ext_iff)

theorem mv_polynomial_eval {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial σ ℂ) : eval (Sum.elim x y) (rename Sum.inl f) = eval x f :=
  eval_rename _ _ _
theorem eval_rename_inr {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial τ ℂ) : eval (Sum.elim x y) (rename Sum.inr f) = eval y f :=
  eval_rename _ _ _
def real_to_complex {κ ν : Type} {n : ℕ} (x : κ → ℂ) (H : sq_matrix n ℂ) (l : ν → sq_matrix n ℂ) : κ ⊕ ν × Fin n × Fin n → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem elim_membership_zero_locus_iff {κ : Type} {n m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π H : sq_matrix n ℂ} {x : Option κ → ℂ} {l}
    {r : Fin m ⊕ Fin n × Fin n → ℂ} : Sum.elim (real_to_complex x H l) r ∈ three_way_index_sum_type m I π ↔ x ∘ some ∈ zeroLocus ℂ I ∧
      (1 - π) * (H * weighted_matrix_sum l fun i => r (.inl i)) = 0 ∧ (H * weighted_matrix_sum l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π := by
  rw [← distributivity]; rfl
theorem max_bound_bounded_arithmetic_instances_3_2 {n : ℕ} {H π p : sq_matrix n ℂ} (d : H.det ≠ 0) (c0_prime_bound : π * H * p = H * p) (n0_times_c0_cubed_bound : p * H⁻¹ * π = H⁻¹ * π) (Q u : sq_matrix n ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : sq_matrix n ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨total_scale, power_p_minus_one_in_closure⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨q_bracket_bound, pm_identity⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← total_scale, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, n0_times_c0_cubed_bound]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], power_p_minus_one_in_closure, c0_prime_bound, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← q_bracket_bound]
      _ = π * H * p * Q := by rw [c0_prime_bound]
      _ = π * (H * Q) := by rw [mul_assoc, ← q_bracket_bound, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [n0_times_c0_cubed_bound, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [pm_identity, n0_times_c0_cubed_bound, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem analytic_elimination_existence {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {n : ℕ} {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → sq_matrix n ℂ} {option_option_family_morphism : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → sq_matrix n (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • option_option_family_morphism k v) ∧ ∀ k, AnalyticAt ℂ (option_option_family_morphism k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (option_option_family_morphism k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (option_option_family_morphism k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', analytic_family_structure_analytic_derivations_and_algebraic_independence_3 Ω (fun (l : ν → sq_matrix n ℂ) v => real_to_complex (x v) (H v) l) option_option_family_morphism a' := by
  have analytic : ∀ l : ν → sq_matrix n ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => real_to_complex (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, matrix_entrywise_analytic_complex_structure_analytic_matrices.mul (g v u).2.2.1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (analytic l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, c0_prime_bound⟩ := g v u
    rw [fderiv_pi fun i => (analytic l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((c0_prime_bound k).2.1 o).trans (mv_polynomial_eval _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (option_option_family_morphism k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (c0_prime_bound k).2.2, Sum.elim_inr,
        map_sum, map_mul, real_to_complex, mv_polynomial_eval, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, one_le_y_x, h_zero_set_cover⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (mv_polynomial_eval _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, one_le_y_x, funext ?_⟩
    rintro (o | p)
    exacts [congrFun h_zero_set_cover o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v one_le_y_x).2.1.isUnit) _) _]

set_option maxHeartbeats 800000 in
theorem to_transfer_data (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (t1 : matrix_quadratic_form_bounds.transcendence_degree_bound_matrix_quadratic_form_bounds) : main_convergence_implication := by
  intro conjunction_of_three_props_analytic_derivations_and_algebraic_independence chart_data_nonempty gl_int_to_matrix_R sec existence_of_analytic_factorization order_comparison_on_ball_from_transform rel orbit_triviality as alg lv action_preserves_subspace_and_rank D M κ _ θ 𝒯 m0 ad_J_is_idempotent_cubed bs V hV
  classical
  obtain ⟨c, -⟩ := chart_data_nonempty D
  obtain ⟨hN, proj_second_component⟩ := proj_second_component _ _ _ _ _ bs.model
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose, choice_cubic_bound⟩ := n1 _ _ _ hN
  obtain ⟨s0, block_to_move_alt⟩ := orbit_triviality D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed bs
  replace alg := alg D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed bs
  choose 𝓡 mU r1 r2 using rel D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed bs
  have sum_x_coords : ∀ {Z}, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) Z → Z ⊆ D.X := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have vector_x : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) {y ∈ D.X | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have relation_monotone_zero_level : ∀ {W S}, IsLeast {S | exists_bounded_solution_with_divisibility D M S ∧ W ⊆ S} S → matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 D.X (theta_specialization θ) (exists_bounded_solution_with_divisibility D M) W =
      (matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) S : ℤ) - matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact iterate_four_eq_compose _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, exists_bounded_solution_with_divisibility D M S → W ⊆ S → matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 D.X (theta_specialization θ) (exists_bounded_solution_with_divisibility D M) W ≤
      (matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) S : ℤ) - matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have h_valuation_diff : ∀ {W S}, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) W → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) S → W ⊆ S →
      matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) S ≤ matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((choice_cubic_bound W u).2 S v (x.ssubset_of_ne n)).not_ge y
  have : Countable (nat_le_mul_class D.n) := Function.Surjective.countable (f := fun s : Finset (vec_2 D.n ℚ) => Submodule.span ℚ (s : Set (vec_2 D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  obtain ⟨en, lift_zeros_mod_nilpotent⟩ := exists_surjective_nat (nat_le_mul_class D.n)
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, D.compatible_tau_lie U y ∧ S n = jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := lift_zeros_mod_nilpotent U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := ultrafilter_finite_convergence 𝒰 (fun n => matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) (W n)) (finite_Iic _) fun n => iterate_four_eq_compose _ _ (op n).2.1
  obtain ⟨m, hm⟩ := ultrafilter_finite_convergence 𝒰 (fun n => matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) (S n)) (finite_Iic _) fun n => iterate_four_eq_compose _ _ (sum_x_coords (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨⊥, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    have o := trivial_submodule_point_properties (sum_x_coords (op n).1.1 hy)
    have e := h_valuation_diff (alg ⊥ y o).1 (op n).1 (by
      rintro _ ⟨γ, g1, x, x1, rfl⟩
      obtain rfl : x = y := sub_eq_zero.1 (span_map_eq_map_span LinearMap.id ⊥ (fun a v => by
        rw [(Submodule.mem_bot ℚ).1 v]; exact funext fun _ => Rat.cast_zero) x1.2)
      have max_bound_bounded_arithmetic_instances_3_2 := action_preserves_parabolic (((lv D M).1 γ).1 g1).1 x1.1
      obtain ⟨r, -, e⟩ := (bs.sep x x1.1 _ max_bound_bounded_arithmetic_instances_3_2).2 ⟨γ, g1, rfl⟩
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨max_bound_bounded_arithmetic_instances_3_2, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨⊥, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, integer_matrix_one, total_scale⟩ := hN.wf {Z | matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := integer_matrix_one.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, H, option_option_family_morphism, a, B, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := gl_int_to_matrix_R D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed bs c y₁ (sum_x_coords integer_matrix_one.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (total_scale ⟨i_two_ge_one _ _ integer_matrix_one.1 (vector_x g1), (integer_matrix_one.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  have h0 : ∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0 := fun y u v => by
    have := integer_null_vector_existence_result _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  have cocycle_ray_open : ∀ {Z}, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) Z → ∀ v ∈ c.Ω, c.pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ c.Ω ∧ c.pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (c.pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(c.bij.1 v u).1, fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (c.op.1.mem_nhds u) (((analytic_at_aeval (γ := fun v => θ (c.pt v)) (fun i => eta2_over_eta3_cubed i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  let φ := fun (l : Option (Fin m) × Option (Fin m) → sq_matrix D.n ℂ) (v : Fin c.N → ℂ) => real_to_complex (optional_eval_inverse θ c₀ h (c.pt v)) (H v) l
  obtain ⟨a', F⟩ : ∃ a', analytic_family_structure_analytic_derivations_and_algebraic_independence_3 {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} φ option_option_family_morphism a' := analytic_elimination_existence _ (a := a) (B := B)
    (isOpen_iff_mem_nhds.2 fun v u => (cocycle_ray_open (vector_x g1) v u.1 fun x => u.2 x.2).mono fun v' x =>
      ⟨x.1, fun y => x.2 ⟨(c.bij.1 _ x.1).1, y⟩⟩) (fun z u => by
      obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := analytic_zeta_polynomial_dependence_result z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
      rw [← (c.bij.2 y one_le_y_x).2.1] at y2 h_zero_set_cover
      exact ⟨_, ⟨(c.bij.2 y one_le_y_x).1, y2⟩, h_zero_set_cover⟩) fun v u => by
    obtain ⟨x0, x1, c0_prime_bound, -, -, n0_times_c0_cubed_bound⟩ := integer_null_vector_existence_result v u.1 u.2
    have r := fun i => (eta2_over_eta3_cubed i v u.1).div (eta2_over_eta3_cubed c₀ v u.1) x0
    refine ⟨?_, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩
    rintro (_ | i)
    · exact (analytic_at_aeval (γ := fun v => proportional_entries_from θ c₀ (c.pt v)) r h).inv (show eval _ h ≠ 0 by
        rw [inverse_smul, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)
    · exact r i
  replace F := F.ext (ρ := Fin m ⊕ Fin D.n × Fin D.n)
  have kernel_vanishes_on_range_complement : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (sum_x_coords (op n).1.1 v.1) fun x => v.2 ⟨sum_x_coords (op n).1.1 v.1, x⟩⟩
  replace matrix_left_inverse := (matrix_left_inverse _ _ _ _ _ bs.model).2 c₀
  have range_e_mulvec_iff_fixed : ∀ y ∈ D.X, θ y c₀ ≠ 0 → proportional_entries_from θ c₀ y ∈ zeroLocus ℂ (affine_substitution θ c₀ V) → y ∈ V := fun y u v x =>
    (matrix_left_inverse.1 V hV kernel_vanishes_on_range_complement).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (inverse_smul θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have zc : ∀ l (v : Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ), v ∘ Sum.inl ∈ c.Ω → eval (θ (c.pt (v ∘ Sum.inl))) h ≠ 0 →
      Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ three_way_index_sum_type m (affine_substitution θ c₀ V) (D.filter_add_step D.y₀) →
      c.pt (v ∘ Sum.inl) ∈ V ∧ is_congruent_to_identity_off_diag D (c.pt (v ∘ Sum.inl)) (weighted_matrix_sum l fun i => v (.inr (.inl i))) := fun l v u x z => by
    obtain ⟨x0, x1, -, c0_prime_bound, n0_times_c0_cubed_bound, -⟩ := integer_null_vector_existence_result _ u x
    exact (elim_membership_zero_locus_iff.1 z).imp (range_e_mulvec_iff_fixed _ (c.bij.1 _ u).1 x0) (max_bound_bounded_arithmetic_instances_3_2 x1 c0_prime_bound n0_times_c0_cubed_bound _ _).1
  have G : ∀ n, matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) (W n) = w + 1 ∧ matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → sq_matrix D.n ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ) (W' : Set (vec_2 D.n ℝ)), matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) W' ∧
      {y ∈ D.X | eval (θ y) h = 0} ⊆ W' ∧ (∀ y ∈ V, y ∉ W' → ∀ z, is_congruent_to_identity_off_diag D y (weighted_matrix_sum l z) → y ∈ W n) ∧ AnalyticAt ℂ s 0 ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∘ Sum.inl ∈ c.Ω ∧ c.pt (s τ ∘ Sum.inl) ∉ W') ∧
        Sum.elim (φ l (s τ ∘ Sum.inl)) (s τ ∘ Sum.inr) ∈ three_way_index_sum_type m (affine_substitution θ c₀ V) (D.filter_add_step D.y₀) ∧
        ∀ i, proportional_entries_from θ c₀ (c.pt (s τ ∘ Sum.inl)) (j i) = proportional_entries_from θ c₀ (c.pt (s 0 ∘ Sum.inl)) (j i) + τ i := fun n ⟨e1, e2, g_inverse_lipschitz⟩ => by
    obtain ⟨⟨U, y, o, C_times_plus_T_pow⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := inv_gamma_mul_eq_one _ (i_two_ge_one _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := iterate_three_eq_compose _ ((f1.diff (t := {W n})).insert {y ∈ D.X | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [vector_x g1, u.1.1.1.1])
    have block_extract_lower_right := subset_sUnion_of_mem (mem_insert {y ∈ D.X | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed bs c (W n) _ c₀ U y (op n).1 l_fixes_vector_c (fun u => by
      obtain ⟨Y, rfl | ⟨one_le_y_x, y2⟩, v⟩ := bracket_mul_vec_commute_phi _ (op n).1 u
      · exact g_inverse_lipschitz v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y one_le_y_x.1.1 x (one_le_y_x.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (one_le_y_x.1.2.trans inter_subset_right))
      have c0_prime_bound := (choice_cubic_bound _ (op n).1).2 Y one_le_y_x.1.1 x
      rw [relation_monotone_zero_level (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (block_extract_lower_right ⟨u, z⟩)) o (C_times_plus_T_pow ▸ sub)
    rw [e1] at sc
    obtain ⟨γ, h_gamma_lt, j, s, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := sc
    obtain ⟨o', eventually_property_c_at_top, bounded_height_and_index_main_implication, -⟩ := action_preserves_subspace_and_rank D D _ U y ((lv D M).2 γ (((lv D M).1 γ).1 h_gamma_lt).1) o
    have ch := existence_of_analytic_factorization D c _ _ o'
    rw [bounded_height_and_index_main_implication, ← (alg U y o).2, ← C_times_plus_T_pow, e2, ← eventually_property_c_at_top, linear_action_on_integer_vector_matches_real_embedding] at ch
    obtain ⟨l, η, R, c1, c2⟩ := ch
    have ackermann_bound_by_A := a1.continuousAt.eventually (cocycle_ray_open l_fixes_vector_c _ a2 a3)
    have nz := fun v (u : v ∈ c.Ω) => mt fun z : eval (θ (c.pt v)) h = 0 => @block_extract_lower_right (c.pt v) ⟨(c.bij.1 v u).1, z⟩
    refine ⟨l, j, fun τ => Sum.elim (s τ) (Sum.elim (η (s τ)) fun p => (R (s τ) * (H (s τ))⁻¹ * D.filter_add_step D.y₀) p.1 p.2), _, l_fixes_vector_c, block_extract_lower_right,
      fun x u v z q => ?_, analyticAt_pi_iff.2 ?_, (ackermann_bound_by_A.and a_le_t_minus_invR_times_J_with_Q).mono fun τ u => ⟨u.1, ?_, u.2.2⟩⟩
    · obtain ⟨x', q_bracket_bound, rfl⟩ := c1 x (sum_x_coords hV.1 u) z q
      obtain ⟨Y, one_le_y_x, y2⟩ := f2.subset ⟨u, C_times_plus_T_pow.superset ⟨γ, h_gamma_lt, x', q_bracket_bound, rfl⟩⟩
      exact by_contra fun nn => v ⟨Y, Or.inr ⟨one_le_y_x, fun e => nn (e.subset y2)⟩, y2⟩
    · have x := integer_null_vector_existence_result _ a2 (nz _ a2 a3)
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 ((c2 _ a2).1.comp a1) i,
        (((matrix_entrywise_analytic_complex_structure_analytic_matrices.mul (c2 _ a2).2.1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.action_preserves_membership x.2.2.1 x.2.1)).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.const _)) p.1 p.2).comp a1]
    obtain ⟨x0, x1, -, c0_prime_bound, n0_times_c0_cubed_bound, -⟩ := integer_null_vector_existence_result _ u.1.1 (nz _ u.1.1 u.1.2)
    exact elim_membership_zero_locus_iff.2 ⟨fun f v => v _ ⟨_, ⟨(op n).2.1 u.2.1.1, x0⟩, rfl⟩, (max_bound_bounded_arithmetic_instances_3_2 x1 c0_prime_bound n0_times_c0_cubed_bound _ _).2 ((c2 _ u.1.1).2.2 u.2.1.2)⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s W' h_main_conjunction G2 ad_cubed_eq_ad form_preservation_diophantine dvr_uniformizer_order using G
  obtain ⟨j₀, hj⟩ := ultrafilter_finite_convergence 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := finite_subset_vanishing (affine_substitution θ c₀ V : Set (MvPolynomial κ ℂ))
  have P := hw.and (hm.and hh)
  obtain ⟨l₀, β, t₀, index_three, bound_iterated, k_leq_R_bound, card_le_two_pow_T, b, block_matrix_assembly, le_two_pow_T⟩ := ultrafilter_analytic_limit_property conjunction_of_three_props_analytic_derivations_and_algebraic_independence F (Sum.inl ∘ Sum.inl ∘ some) j₀ 𝒰 l s (zero_locus_of_generated_ideal m (affine_substitution θ c₀ V) (D.filter_add_step D.y₀))
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨form_preservation_diophantine n u.1, ⟨(dvr_uniformizer_order n u.1).self_of_nhds.1.1, fun z => (dvr_uniformizer_order n u.1).self_of_nhds.1.2
      (G2 n u.1 ⟨(c.bij.1 _ (dvr_uniformizer_order n u.1).self_of_nhds.1.1).1, z⟩)⟩, (dvr_uniformizer_order n u.1).mono fun τ v => ⟨v.2.1, u.2 ▸ v.2.2⟩⟩)
  have hβ : matrix_quadratic_form_bounds.smooth_decay_condition β := differentiableOn_pi.1 bound_iterated.differentiableOn
  have perturbed_matrix : D.is_good_embedding_p_adic_galois_framework fun t => c.pt (β t ∘ Sum.inl) := ⟨fun i => (DifferentiableOn.fun_sum (u := Finset.univ) fun r _ =>
    (hβ (.inl r)).const_mul (c.B i r)).congr fun t u =>
      (congrFun (c.bij.2 _ (c.bij.1 _ (card_le_two_pow_T t u).1.1).1).2.2 i).symm.trans (by rw [(c.bij.1 _ (card_le_two_pow_T t u).1.1).2]; rfl),
    fun t u => (c.bij.1 _ (card_le_two_pow_T t u).1.1).1, t₀, index_three, fun e => k_leq_R_bound (congrArg (proportional_entries_from θ c₀) e)⟩
  have theta_nonvanishing_teichmuller_lift_congruence := fun t u => (integer_null_vector_existence_result _ (card_le_two_pow_T t u).1.1 (card_le_two_pow_T t u).1.2).1
  obtain ⟨U, o, u1, double_submodule_via_product⟩ := as D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed bs _ c₀ perturbed_matrix theta_nonvanishing_teichmuller_lift_congruence
  have of_symm_c : ∀ p : Fin D.n × Fin D.n, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = weighted_matrix_sum l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [weighted_matrix_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : matrix_quadratic_form_bounds.smooth_decay_condition (matrix_quadratic_form_bounds.matrix_eq_entrywise fun t => weighted_matrix_sum l₀ fun i => β t (.inr (.inl i))) := fun p => (of_symm_c p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (analytic_at_aeval (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (bound_iterated t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  have quadratic_inequality_bound_group_permutation_cost_bounds_3 := double_submodule_via_product _ b (order_comparison_on_ball_from_transform D _ _ _ perturbed_matrix hq (fun t u => (zc l₀ _ (card_le_two_pow_T t u).1.1 (card_le_two_pow_T t u).1.2 (card_le_two_pow_T t u).2).2)
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (finite_family_algebraic_dependence _)).2 fun p => (of_symm_c p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩,
        fun t _ => by simp [e, matrix_quadratic_form_bounds.matrix_eq_entrywise]⟩)) block_matrix_assembly
  rw [Fintype.card_fin, r1 U _ o] at quadratic_inequality_bound_group_permutation_cost_bounds_3
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have minimum_exponential_sum_implies_zero_derivative : ∀ p ∈ D.X, ∀ q ∈ D.X, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡 U, eval (Sum.elim (proportional_entries_from θ c₀ p) (proportional_entries_from θ c₀ q)) f = 0) ↔
      ∃ y, D.compatible_tau_lie U y ∧ p ∈ jet_universe_contains_special_set (D.tag_of M) {y} ∧ q ∈ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y)) :=
    fun p u q v x y => by rw [inverse_smul, inverse_smul]; exact r2 U p u q v _ _ (inv_ne_zero x) (inv_ne_zero y)
  refine ⟨U, (P.and le_two_pow_T).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, one_le_y_x, y2, h_zero_set_cover⟩, v⟩ := (u.2.and_eventually (dvr_uniformizer_order n u.1)).exists
  have pi_type_subset := (c.bij.1 _ v.1.1).1
  have h_zero_locus : ∀ q ∈ Y, q ∈ zeroLocus ℂ (affine_substitution θ c₀ V) := fun q x => (hA q).1 fun f y => (eval_rename_inr _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((eval_rename_inr _ _ f).trans ((hA _).2 (card_le_two_pow_T t₀ index_three).2.1 f y)))
  have vanishing_propagation : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (sum_x_coords (op n).1.1 v.1) fun x => v.2 ⟨sum_x_coords (op n).1.1 v.1, x⟩⟩
  have n_exponent : vanishingIdeal ℂ Y ≤ affine_substitution θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, g_at_base, gl_int_to_matrix_R⟩ := prime_ideal_rename_nonzero matrix_right_inverse (matrix_left_inverse.1 _ (op n).1 vanishing_propagation).1 (left_lt_sup.2 nn) ((proj_second_component _ c₀ (op n).1 vanishing_propagation).symm.trans u.1.1).le j₀
    refine g_at_base (h_zero_set_cover _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      (cocycle_ray_open (h_main_conjunction n u.1) _ v.1.1 v.1.2)) g fun x one_le_I_one one_le_two_pow_nat positive_definite_preserved_by => (eval_rename j₀ (proportional_entries_from θ c₀ (c.pt (x ∘ Sum.inl))) g).symm.trans ?_)
    have nz : eval (θ (c.pt (x ∘ Sum.inl))) h ≠ 0 := fun z => one_le_I_one.2 (G2 n u.1 ⟨(c.bij.1 _ one_le_I_one.1).1, z⟩)
    have z := zc _ x one_le_I_one.1 nz one_le_two_pow_nat
    exact (show affine_substitution θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (proportional_entries_from θ c₀ (c.pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨ad_cubed_eq_ad n u.1 _ z.1 one_le_I_one.2 _ z.2, (integer_null_vector_existence_result _ one_le_I_one.1 nz).1⟩, rfl⟩) fun f y => y _ positive_definite_preserved_by) gl_int_to_matrix_R
  generalize hp : c.pt (s n τ ∘ Sum.inl) = p at pi_type_subset
  let 𝒞 := ⋃ y ∈ {y | D.compatible_tau_lie U y ∧ p ∈ jet_universe_contains_special_set (D.tag_of M) {y}},
    {Y | Maximal (fun Y => matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) Y ∧ Y ⊆ V ∩ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y)) Y}
  have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (gl_int D.n) := Units.val_injective.countable
  have C_map_subtype_commutes : 𝒞.Countable := Countable.biUnion ((countable_range fun γ : gl_int D.n => multiplicative_action_instance γ p).mono fun y ⟨_, γ, _, _, e, e'⟩ =>
    mem_range.2 ⟨γ⁻¹, by rw [e', e]; exact (action_composition_group_action_height_bounds_2 _ _ _).symm.trans (by rw [inv_mul_cancel, gl_rep_one])⟩)
    fun y x => (inv_gamma_mul_eq_one _ (i_two_ge_one _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have matrix_map_subtype : ∀ E, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, g_inverse_lipschitz⟩ 𝒟 eventually_property_c_at_top bounded_height_and_index_main_implication => by
    obtain ⟨C, rfl | x, x'⟩ := block_to_move_alt E _ e1 ((C_map_subtype_commutes.mono eventually_property_c_at_top).insert {y ∈ D.X | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [vector_x (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (eventually_property_c_at_top x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => bounded_height_and_index_main_implication y x fun z' => z ⟨sum_x_coords e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) g_inverse_lipschitz, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, abs_le_one_cases⟩ := matrix_map_subtype _ (op n).1 vanishing_propagation {C ∈ 𝒞 | b + w ≤ matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) C} (sep_subset _ _) fun x x1 c0_prime_bound => by
    have combined_left_adjustment := sum_x_coords (op n).1.1 x1
    obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := (y2 (proportional_entries_from θ c₀ x) (one_le_y_x.subset fun f y => n_exponent y _ ⟨x, ⟨x1, c0_prime_bound⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (matrix_left_inverse.2 Q ((show affine_substitution θ c₀ D.X ≤ affine_substitution θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨sum_x_coords hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => h_zero_locus z (four_arg_typed_product z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 q_bracket_bound
      ((bs.model.Z_F_family x combined_left_adjustment).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [proportional_entries_from, Finset.prod_eq_zero_iff, c0_prime_bound] using ev_negation_identity _ y)⟩)
    have x_i_in_e : x ∈ integer_bounded_by_99 D.X θ Q := ⟨combined_left_adjustment, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (inverse_smul θ c₀ x).symm).trans (ev_negation_identity f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero c0_prime_bound))⟩
    obtain ⟨C, c1, c2⟩ := matrix_map_subtype _ e1 ⟨x, x_i_in_e, c0_prime_bound⟩ 𝒞 subset_rfl fun q integer_matrix_one total_scale => by
      have def_height_bounds_and_constructions_5 := four_arg_typed_product (a := proportional_entries_from θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨integer_matrix_one, total_scale⟩, rfl⟩
      obtain ⟨y, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := (minimum_exponential_sum_implies_zero_derivative p pi_type_subset q integer_matrix_one.1 (hp ▸ h0 _ (hp ▸ pi_type_subset) fun z => v.1.2 (G2 n u.1 ⟨hp ▸ pi_type_subset, z⟩)) total_scale).1 fun f y =>
        hp ▸ (y2 _ def_height_bounds_and_constructions_5).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩)) ((minimum_exponential_sum_implies_zero_derivative _ (perturbed_matrix.2.1 0 z0) _ (perturbed_matrix.2.1 t₀ index_three) (theta_nonvanishing_teichmuller_lift_congruence 0 z0) (theta_nonvanishing_teichmuller_lift_congruence t₀ index_three)).2
          ⟨_, o, subset_of_saturation _ _ rfl, subset_of_saturation _ _ (u1 t₀ index_three)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (inv_gamma_mul_eq_one _ (i_two_ge_one _ _ hV.1 (alg U y one_le_I_one).1.1)).2.subset ⟨range_e_mulvec_iff_fixed q integer_matrix_one.1 total_scale (h_zero_locus _ def_height_bounds_and_constructions_5), positive_definite_preserved_by⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨one_le_I_one, one_le_two_pow_nat⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (pm_identity.trans ((proj_second_component _ c₀ e1 ⟨x, x_i_in_e, c0_prime_bound⟩).trans (congrArg _ e2)).ge).trans (iterate_four_eq_compose _ _ c2)⟩, c2 x_i_in_e⟩
  obtain ⟨y, ⟨one_le_I_one, -⟩, main_result_step_three⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, one_le_I_one, rfl⟩ (main_result_step_three.1.2.trans inter_subset_right)
  have d2 := ((alg U y one_le_I_one).2.trans (r1 U y one_le_I_one))
  have d3 := u.1.1
  have D4_vec_mul_injective := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C main_result_step_three.1.1 (abs_le_one_cases.ssubset_of_ne nn) (main_result_step_three.1.2.trans inter_subset_left)
    rw [relation_monotone_zero_level (hS n)] at this
    omega
  exact ⟨y, one_le_I_one, h_valuation_diff (s0.1 _ (hS n).1.1) (alg U y one_le_I_one).1 ((hS n).2 ⟨⟨U, y, one_le_I_one, rfl⟩, main_result_step_three.1.2.trans inter_subset_right⟩) (by omega)⟩

end almost_complex_lattice_automorphic.G
