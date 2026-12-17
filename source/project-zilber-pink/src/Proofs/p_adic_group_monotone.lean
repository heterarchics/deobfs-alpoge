import Proofs.congruence_adic_completion
import Proofs.approximation_lifting
import Proofs.unit_separated_ring

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
open Matrix filtration_structure_filtration_weight_decomposition modulus_exponent_shifted MvPowerSeries
open frobenius_lift_framework (graded_structure)
variable {n l m m' p N : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : matrix_inverse_data n m R} {a' : matrix_inverse_data n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A} {Y Y' g k k' G G' Γ : sq_matrix n A}
  {φ : A →+* A} {ψ : B →+* B} {S : Subring A}
theorem group_mem_map_ring_hom (h2 : IsUnit (2 : A)) (τ : A →+* B) {S' : Subring B} (hA : ∀ a ∈ S, τ a ∈ S') (le : Λ ≤ Λ') (h : g ∈ algebraic_group_decomposition.G H Λ S) :
    g.map τ ∈ algebraic_group_decomposition.G H Λ' S' :=
  (sup_le (algebraic_group_decomposition.t_upper_bound fun ν u a b => Submonoid.mem_comap.2 ((algebraic_group_decomposition.phi_map_matrix_commutes τ ν u).symm ▸ algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T ν (hA _ a) (hA _ b))))
    (algebraic_group_decomposition.upper_monotone_in_level fun i a b x c => Submonoid.mem_comap.2 ((algebraic_group_decomposition.map_x_component τ h2 i x).symm ▸ algebraic_group_decomposition.root_elem_in_group_G a (le b) (hA _ c))) :
    algebraic_group_decomposition.T H S ⊔ algebraic_group_decomposition.U H S Λ ≤ (algebraic_group_decomposition.G H Λ' S').comap (τ.mapMatrix : sq_matrix n A →+* sq_matrix n B)) h
theorem group_mem_implies (h : g ∈ algebraic_group_decomposition.G H Λ S) : multiplicative_submultiplicative H Λ g := by
  have one : multiplicative_submultiplicative H Λ (1 : sq_matrix n A) := diagonal_matrix_weight_support Λ.zero_mem _
  let M : Submonoid (sq_matrix n A) := ⟨⟨{g | multiplicative_submultiplicative H Λ g}, fun a b => multiplicative_submultiplicative.mul a b fun _ s _ t => Λ.add_mem s t⟩, one⟩
  refine (sup_le (algebraic_group_decomposition.t_upper_bound fun ν u _ _ => diagonal_matrix_weight_support Λ.zero_mem _) (algebraic_group_decomposition.upper_monotone_in_level fun i _ b x _ => ?_) : _ ≤ M) h
  have s : multiplicative_submultiplicative H Λ (ad H.L A (Pi.single i 1)) := vector_weight_support.ad fun j e => by
    by_cases c : j = i
    · exact c ▸ b
    · exact (e (Pi.single_eq_of_ne c _)).elim
  exact (one.add (s.smul _)).add (multiplicative_submultiplicative.smul (M.pow_mem s 2) _)
theorem constraint_relaxation (h : weight_condition_and_lattice_diff H Λ g) : weight_condition_and_lattice_diff H ⊤ g := ⟨h.1, fun _ _ _ => trivial⟩
theorem existence_of_good_chart_and_polynomials (h : index_type_third_coproduct p H μ Λ G) : index_type_third_coproduct p H μ ⊤ G := let ⟨g, a, b⟩ := h; ⟨g, constraint_relaxation a, b⟩
theorem top_monotone_p_adic_approximation_main_4 (h : p_adic_field_data p H Λ N Γ) : p_adic_field_data p H ⊤ N Γ := ⟨h.1, h.2.1, fun _ _ _ => trivial⟩
theorem ratio_of_values_A1 (h : weight_condition_and_lattice_diff H Λ g) : g * g⁻¹ = 1 := mul_nonsing_inv _ (bounded_det_F h)
theorem property_z_monotone_in_R (h : weight_condition_and_lattice_diff H Λ g) : g⁻¹ * g = 1 := nonsing_inv_mul _ (bounded_det_F h)
theorem factorial_power_bound_inductive_growth_and_conjugacy_bounds (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) (g : sq_matrix n A) : (g.map τ).map ψ = (g.map φ).map τ :=
  Matrix.ext fun i j => RingHom.congr_fun e (g i j)
theorem phi_galois_ring_map_compat (h : commutes_with_all_tovs φ G G' k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : commutes_with_all_tovs ψ (G.map τ) (G'.map τ) (k.map τ) := by
  rw [commutes_with_all_tovs, factorial_power_bound_inductive_growth_and_conjugacy_bounds τ e, ← Matrix.map_mul, ← Matrix.map_mul, h]
theorem map_preservation_p_adic_approximation_main_3 (h : index_type_third_coproduct p H μ Λ G) (τ : A →+* B) : index_type_third_coproduct p H μ Λ (G.map τ) :=
  let ⟨_, a, b⟩ := h; ⟨_, map_weight_support_and_adic_conditions_3 a τ, by rw [b, Matrix.map_mul, map_weight_support_and_adic_conditions_4]⟩
theorem smul_map_commute (τ : A →+* B) (c : A) (g : sq_matrix n A) : (c • g).map τ = τ c • g.map τ := Matrix.ext fun _ _ => map_mul τ _ _
theorem identity_map_ofReal (τ : A →+* B) : (1 : sq_matrix n A).map τ = 1 := map_one τ.mapMatrix
theorem matrix_condition_map_ring_hom (h : p_adic_field_data p H Λ N Γ) (τ : A →+* B) : p_adic_field_data p H Λ N (Γ.map τ) :=
  ⟨fun v => by simpa using map_congruence τ h.1 v, let ⟨_, e⟩ := h.2.1; ⟨_, by rw [← Matrix.map_mul, e, smul_map_commute, identity_map_ofReal, map_pow, map_natCast]⟩,
    multiplicative_submultiplicative.map (H := H) (S := Λ) h.2.2 τ⟩
theorem regular_det_of_regular_p (r : IsRegular (p : A)) (h : p_adic_field_data p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨Γ', e⟩ := h.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem congruence_condition_map_ring_hom (h : is_eisenstein_conjugate p H a φ x G) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : is_eisenstein_conjugate p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  exact ⟨_, by rw [← RingHom.comp_assoc x τ ψ, e]; exact ideal_relation_map τ t (ideal_pp_map τ), Matrix.map_mul⟩
theorem extended_condition_map_ring_hom (h : compatible_family_truncated_gauge_approximation p H μ Λ a φ G x k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : compatible_family_truncated_gauge_approximation p H μ Λ a ψ (G.map τ) (τ.comp x) (k.map τ) :=
  let ⟨a, b, _, c, d⟩ := h; ⟨map_weight_support_and_adic_conditions_3 a τ, quotient_ker_map_first b τ, _, congruence_condition_map_ring_hom c τ e, phi_galois_ring_map_compat d τ e⟩
theorem iterate_ring_hom_compatibility {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) : (ψ ^ N : B →+* B).comp τ = τ.comp (φ ^ N : A →+* A) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih]; rfl
theorem matrix_construction_map_ring_hom {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) : (exponent_q_P φ G Γ N).map τ = exponent_q_P ψ (G.map τ) (Γ.map τ) N := by
  have : ∀ N, (iterate_map_multiply φ G N).map τ = iterate_map_multiply ψ (G.map τ) N := fun N => by
    induction N with
    | zero => exact identity_map_ofReal τ
    | succ N ih => rw [iterate_map_multiply, iterate_map_multiply, Matrix.map_mul, ← ih, factorial_power_bound_inductive_growth_and_conjugacy_bounds τ e]
  rw [exponent_q_P, exponent_q_P, Matrix.map_mul, this, factorial_power_bound_inductive_growth_and_conjugacy_bounds τ (iterate_ring_hom_compatibility e N)]
theorem relation_respects_ideal_map {J : Ideal B} (τ : A →+* B) (h : cell_lifting_data (Ideal.span {π}) x x') (e : τ π ∈ J) : cell_lifting_data J (τ.comp x) (τ.comp x') := fun f => by
  obtain ⟨c, u⟩ := Ideal.mem_span_singleton'.1 (h f)
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, ← u, map_mul]
  exact J.mul_mem_left _ e
theorem unit_conjugate (embed_to_r_vector : power_series_ring_properties) (hp : p.Prime) {ψ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A} (w : frobenius_lift_condition_p_adic_valuation_galois_2 p φ ψ) : φ.comp constantCoeff = constantCoeff.comp ψ :=
  ((embed_to_r_vector p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique ⟨rfl, fun i => by simp⟩
    ⟨RingHom.ext fun a => congrArg constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
theorem cons_bit (embed_to_r_vector : power_series_ring_properties) (hp : p.Prime) {ψ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A} (w : frobenius_lift_condition_p_adic_valuation_galois_2 p φ ψ) :
    ψ.comp (MvPowerSeries.map φ) = (MvPowerSeries.map φ).comp ψ :=
  have z := (embed_to_r_vector p m A φ hp w.1 w.2.1).2.2.2.2
  (z.1 _ _ z.2.1 (C.comp (φ.comp φ)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
    ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩ ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩
theorem Z_satisfies_relation (embed_to_r_vector : power_series_ring_properties) (hp : p.Prime) (P : p_adic_complete_regular p A) (l : Lift p φ) {J : Ideal B} {u v : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* B} (c : u.comp C = v.comp C)
    (hu : ∀ i, u (X i) ∈ J) (boolean_component_weight : ∀ i, v (X i) ∈ J) : cell_lifting_data J u v := fun f => Ideal.Quotient.eq.1 (RingHom.congr_fun
  (((embed_to_r_vector p m A φ hp P l).2.2.2.2.1 _ ⊥ inferInstance ((Ideal.Quotient.mk J).comp (v.comp C)) 0 fun _ => zero_mem _).unique
    (y₁ := (Ideal.Quotient.mk J).comp v) (y₂ := (Ideal.Quotient.mk J).comp u) ⟨rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (boolean_component_weight i)⟩
    ⟨c ▸ rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hu i)⟩) f)
section
variable (hp : p.Prime) {σ : R →+* R} (p_lifts_to_ring : Lift p σ) (s : Function.Surjective σ)
include p_lifts_to_ring s
theorem lift_uniqueness_mod_p (c : R) : ∃ u v, c = u ^ p + p * v := by
  obtain ⟨u, rfl⟩ := s c
  obtain ⟨v, e⟩ := Ideal.mem_span_singleton.1 (p_lifts_to_ring u)
  exact ⟨u, v, by rw [← e, add_sub_cancel]⟩
theorem derivation_vanishes_via_etale (P : p_adic_complete_regular p A) (d : Derivation ℤ A A) (j : R →+* A) (c : R) : d (j c) = 0 := krull_intersection_zero P.2 fun k => by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, v, rfl⟩ := lift_uniqueness_mod_p p_lifts_to_ring s c
    have m := Ideal.mem_span_singleton_self (p : A)
    rw [map_add, map_pow, map_mul, map_natCast, map_add, d.leibniz_pow, d.leibniz, d.map_natCast, smul_zero, add_zero, pow_succ',
      nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul m (Ideal.mul_mem_left _ _ (ih u))) (Ideal.mul_mem_mul m (ih v))
include hp in
theorem congruence_implies_equality_pi_adic (hs : ∀ z, (∀ k, π ^ k ∣ z) → z = 0) (q : π ∣ p) (h : cell_lifting_data (Ideal.span {π}) x x') : x' = x :=
  RingHom.ext fun c => sub_eq_zero.1 (hs _ fun k => by
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      obtain ⟨u, v, rfl⟩ := lift_uniqueness_mod_p p_lifts_to_ring s c
      have e : x' (u ^ p + p * v) - x (u ^ p + p * v) =
          (∑ i ∈ Finset.range p, x' u ^ i * x u ^ (p - 1 - i)) * (x' u - x u) + p * (x' v - x v) := by
        rw [(Commute.all _ _).geom_sum₂_mul]; simp only [map_add, map_pow, map_mul, map_natCast]; ring
      rw [e, pow_succ']
      exact dvd_add (mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub (Ideal.mem_span_singleton.1 (h u))).2 (q.mul_right _)) (ih u))
        (mul_dvd_mul q (ih v)))
end
variable (K : hensel_lift_structure p H μ Λ) (o : a.base_change_data p H μ Λ)
include K o
theorem is_lift_unique (d : subspace_data_structure p I π) (m : cell_lifting_data (Ideal.span {π}) x x') (m' : cell_lifting_data (Ideal.span {π}) x x'') (t : weight_decomposition_data H a I x x' Y)
    (t' : weight_decomposition_data H a I x x'' Y') (f : strict_weight_vanishing H μ (Y * Γ)) (f' : strict_weight_vanishing H μ (Y' * Γ)) (r : IsRegular Γ.det) : x' = x'' ∧ Y = Y' := by
  have m₃ := congruent_trans (congruent_symm m) m'
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ a o A I π _ _ d m₃
  obtain ⟨u, c⟩ := K.ty _ _ a o A I π _ _ d m
  obtain rfl := (K.ty _ _ a o A I π _ _ d m').1.unique t' ((c Y t).2.2.2 _ _ m₃ z)
  obtain rfl := K.semitriviality_mod_p o d m₃ z (cancel_2 f (det_mul Y Γ ▸ (bounded_det_F (c Y t).1).isRegular.mul r) (Matrix.mul_assoc Z Y Γ ▸ f'))
  exact ⟨rfl, u.unique t t'⟩
theorem existence_of_lift_p_adic_approximation_main (d : subspace_data_structure p I π) (x : R →+* A) {Z} (u : weight_condition_and_lattice_diff H Λ k) (f : strict_weight_vanishing H μ k) (z : main_arithmetic_geometry_results H μ Λ Z) (h : strict_weight_vanishing H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, cell_lifting_data (Ideal.span {π}) x x' ∧ weight_decomposition_data H a I x x' Y ∧ strict_weight_vanishing H μ (Y * k⁻¹ * Γ) := by
  have E := K.h_mu_property A I d.2.2.1 d.2.2.2.1
  have lo : ∀ {Z}, main_arithmetic_geometry_results H μ Λ Z → weight_condition_and_lattice_diff H Λ (ex H (π • Z)) := fun z => E.ex_mul_vec_eq_id fun i e => z i (right_ne_zero_of_mul e)
  obtain ⟨g1, g2⟩ := K.gl_int_to_matrix_R _ _ a o A I π x d
  obtain ⟨Z₁, ⟨integer_matrix_one, f1⟩, -⟩ := g2 _ (bounded_mul_F (lo z) u) fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.ex_base_change, show Ideal.Quotient.mk (Ideal.span {π}) ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)),
      show ex H (0 : vec_2 n (A ⧸ Ideal.span {π})) = 1 by simp [ex, L.ad_zero_simultaneous_diagonalization_lie], Matrix.one_mul]
    exact quotient_ker_map_first f _ : strict_weight_vanishing H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  obtain ⟨x', ⟨m, Y, t, f2⟩, -⟩ := g1 Z₁ integer_matrix_one
  refine ⟨x', Y, m, t, ?_⟩
  have := relation_mul_limit_integral_valuation (relation_mul_limit_integral_valuation f2 (product_inverse_in_S f1 (bounded_det_F (bounded_mul_F (bounded_mul_F (lo z) u) (lo integer_matrix_one))))) h
  rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Y, ratio_of_values_A1 (lo integer_matrix_one), Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Y * k⁻¹), property_z_monotone_in_R (lo z), Matrix.mul_one] at this
variable (K' : hensel_lift_structure p H μ Λ') (o' : a'.base_change_data p H μ Λ') {η : R' →+* R} {k₀ : sq_matrix n R} (u : weight_condition_and_lattice_diff H Λ' k₀)
  (fl : ∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H a a' (a.d i) (.id R) η k₀⁻¹)
include K' o' u fl
theorem pull (d : subspace_data_structure p I π) (m : cell_lifting_data (Ideal.span {π}) x x') (t : weight_decomposition_data H a I x x' Y) :
    weight_decomposition_data H a' I (x.comp η) (x'.comp η) ((k₀.map x')⁻¹ * Y * k₀.map x) := by
  obtain ⟨⟨Y', t', -⟩, -⟩ := K'.ty _ _ a' o' A I π (x.comp η) (x'.comp η) d fun f => m (η f)
  rwa [← inv_map_ring_hom (bounded_det_F u), ← K.nat _ _ a o A _ _ a' Λ' η _ o' fl I π x x' Y Y' d m t t', Matrix.mul_assoc, ← Matrix.map_mul, property_z_monotone_in_R u,
    identity_map_ofReal, Matrix.mul_one]
theorem transfer_condition_along_lift {G₀} (f : strict_weight_vanishing H μ k₀) (b : is_eisenstein_conjugate p H a' a.φ η G₀) (c : commutes_with_all_tovs a.φ G₀ a.G k₀) (le : Λ ≤ Λ') (P : p_adic_complete_regular p A) (l : Lift p φ)
    (h : compatible_family_truncated_gauge_approximation p H μ Λ a φ G x k) : compatible_family_truncated_gauge_approximation p H μ Λ' a' φ G (x.comp η) (k * k₀.map x) := by
  obtain ⟨h1, h2, _, ⟨Y, t, rfl⟩, h3⟩ := h
  obtain ⟨Y₀, t₀, rfl⟩ := b
  have d := teichmuller_lift_p_odd_prime K.hp.1 K.hp.2 P
  have s₀ := ideal_relation_map x t₀ (ideal_pp_map x)
  have s := pull K o K' o' u fl d t.1 t
  refine ⟨bounded_mul_F ⟨h1.1, fun i j e => le (h1.2 i j e)⟩ (map_weight_support_and_adic_conditions_3 u x), relation_mul_limit_integral_valuation h2 (quotient_ker_map_first f x), _,
    ⟨_, ((K'.ty _ _ a' o' A _ _ _ _ d s₀.1).2 _ s₀).2.2.2 _ _ s.1 s, rfl⟩, ?_⟩
  have e : a.G.map x * k₀.map x = k₀.map (x.comp a.φ) * (Y₀.map x * a'.G.map (x.comp η)) := by
    rw [← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul]; rfl
  rw [commutes_with_all_tovs, ← Matrix.mul_assoc, h3, Matrix.map_mul, show (k₀.map x).map φ = k₀.map (φ.comp x) from rfl]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 u _)), e]

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.Y
