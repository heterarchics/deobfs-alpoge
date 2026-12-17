import Proofs.abelian_smooth_model
import Proofs.modular_form_vanishing_height
import Proofs.empty_module_placeholder

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField MvPolynomial ring_automorphism_lifting.K vanishing_ideal_cone_geometry

variable {K : field_structure_def} {B : proper_integral_group_object_galois_stabilizer_arithmetic K} {ι F : Type} [Field F] {c : affine_cover_data_matrix_quadratic_forms B.X ι} {R : Subring F}

theorem affine_cover_data_matrix_quadratic_forms.lifts_to.spec_point_scalar_equiv {P : AlgebraicGeometry.Spec (.of F) ⟶ B.X.left} {x y : ι → F}
    (h : c.lifts_to P x) : c.lifts_to P y ↔ ∃ a : Fˣ, y = a • x :=
  affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ h

theorem affine_cover_data_matrix_quadratic_forms.lifts_to.subset_lemma {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {P : valuation_ring_structure B (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))} {x : ι → ℂ} {y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (h : c.lifts_to P.additive_spec_hom_left_component x) (hy : ∀ i, e (y i) = x i) : ∃ Q : main_structure_unitary_approximation_setup B, c.lifts_to Q.additive_spec_hom_left_component y := by
  obtain rfl := funext hy
  exact (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.subset_lemma ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e (P := P.hom) h).imp
    fun _ => And.left

theorem stalk_image_membership_iff [NumberField K] {w : rule_entry K} (E : padic_data w) (z : K) : z ∈ germ_image_set w ↔ ‖E.e z‖ ≤ 1 := by
  have : w = galois_stabilizer_arithmetic.padic_norm_roots_of_unity.height_one_ideal (E.e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext E.above)
  exact (congrArg (z ∈ germ_image_set ·) this).to_iff.trans (galois_stabilizer_arithmetic.padic_norm_roots_of_unity.valuation_le_one_iff_norm_le_one_padic_norm_bounds_and_embeddings _)

private theorem p_adic_eval_norm_strict_bound {p : ℕ} [Fact p.Prime] {ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {O : Subring K}
    (mem : ∀ z : K, z ∈ O ↔ ‖ε (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic z)‖ ≤ 1) {π : O} (hπ : Irreducible π) {y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (int : ∀ i, y i ∈ padic_integral_closure ε) {Φ Ψ : MvPolynomial ι O} {l : ℕ}
    (zero : aeval y (map O.subtype (Φ ^ l - C π * Ψ)) = 0) :
    ‖ε (eval₂ ((algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic).comp O.subtype) y Φ)‖ < 1 := by
  have small : ‖ε (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic π)‖ < 1 := not_le.1 fun h => hπ.not_isUnit (.of_mul_eq_one ⟨(π : K)⁻¹, by
    rw [mem, map_inv₀, map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h⟩ (Subtype.ext (mul_inv_cancel₀ fun z => hπ.ne_zero (Subtype.ext z))))
  rw [aeval_def, eval₂_map, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, sub_eq_zero] at zero
  refine lt_of_pow_lt_pow_left₀ l zero_le_one ?_
  rw [one_pow, ← norm_pow, ← map_pow, zero, map_mul, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (padic_integral_closure_membership.1 ?_)
  rw [eval₂_eq]
  exact sum_mem fun m _ => mul_mem (padic_integral_closure_membership.2 ((mem _).1 (Ψ.coeff m).2)) (prod_mem fun i _ => pow_mem (int i) _)

theorem unit_scaling_valuation_equiv {x : ι → F} {a : Fˣ} : is_denominator R (a • x) 1 ↔ is_denominator R x (a⁻¹ : Fˣ) := by
  simp [is_denominator, Units.smul_def, div_eq_mul_inv, mul_comm]

section
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {ψ : ι → V (Fin g) → ℂ} {S : Type} [CommRing S]

private theorem modular_form_even_weight {q : ℕ} {F : V (Fin g) → ℂ} (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F) :
    periodic_eigenform_structure (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : pair_of_rational_vectors (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • lattice_span l = replace_form (2 • k • m) := by
    ext <;> simp [replace_form, lattice_span, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem homogeneous_polynomial_preserves {q : ℕ} (h : ∀ l, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(periodic_eigenform_structure.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => modular_form_even_weight (h l)) fun d hd => ?_).c_prime_is_valid,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (replace_form l) a) • (ψ · (a + replace_form l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ, sqrt_eight_lambda_eta, ← zpow_natCast, ← ex_mul_pow]
    push_cast
    rw [mul_assoc]

private theorem homogeneous_poly_eval_weighted_bound {q n : ℕ} (h : ∀ i, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q (ψ i)) (f : S →+* ℂ)
    {Φ : MvPolynomial ι S} (hΦ : Φ.IsHomogeneous n) : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (n * q) (fun a => eval₂ f (ψ · a) Φ) ∧
      ∀ z : ℂ, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (n * q) (z • fun a => eval₂ f (ψ · a) Φ) := by
  have form := homogeneous_polynomial_preserves h (hΦ.map f)
  simp only [eval_map] at form
  exact ⟨form, fun z => (eigenvalue_eigenspace_submodule X.Ω X.lattice (n * q)).smul_mem z form⟩

theorem eval_fixed_under_action {σ : Γ} (h : ∀ i, conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (ψ i) (ψ i)) {f : S →+* ℂ}
    (hf : ∀ s, σ.1 (f s) = f s) (Φ : MvPolynomial ι S) :
    conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (fun a => eval₂ f (ψ · a) Φ) fun a => eval₂ f (ψ · a) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C s => exact fun a => ⟨1, one_ne_zero, fun _ _ => by simp [hf]⟩
  | add p q hp hq =>
    intro a
    obtain ⟨⟨n, n₀, hn⟩, m, m₀, hm⟩ := And.intro (hp a) (hq a)
    exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' k => by
      simp only [eval₂_add, map_add, hn a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
        hm a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))]⟩
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X, Pi.mul_def] using X.equiv_pair_mul_theta_series_lattice_action_2 hp (h i)

end

theorem main_result_prime_avoidance {r : ℕ} (hr : r.Prime) (scheme : main_conjecture_statement_matrix_quadratic_forms_2) (regular : local_ring_reduction_to_complex)
    (iso : diophantine_transfer_property) (h_integrality_2 : main_divisibility_theorem_matrix_quadratic_forms r) (retract : existence_of_isogeny_data r) (basis : p_adic_divisibility_theorem)
    (bounded : existence_of_integrality_multiplier r) (model : abelian_variety_moduli_existence_matrix_quadratic_forms_3) : implies_proper_smooth_model (· ≠ r) := by
  intro K _ A w E ne good
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) := ⟨(IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, X, cont, galois_fixed_matrix_entries, model⟩ := model K A e
  replace galois_fixed_matrix_entries := galois_fixed_matrix_entries w E r hr ne.symm good
  have nd : ¬ E.p ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 d)
  obtain ⟨W, N, Q', Q, q, n, κ, tensor_extraction, bal⟩ := retract K e _ k X E.p E.e nd galois_fixed_matrix_entries cont
  obtain ⟨infinite_place_coefficient_data, -, -, low⟩ := bounded K e _ k X E.p E.e nd galois_fixed_matrix_entries cont
  obtain ⟨π, hπ⟩ : ∃ π : (germ_image_set w).toSubring, Irreducible π :=
    IsDiscreteValuationRing.exists_irreducible (germ_image_set w)
  have s₀ : 16 * r ^ 2 * q ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hr.ne_zero)) tensor_extraction.ne_zero
  have even : Even (16 * r ^ 2 * q) := ⟨8 * r ^ 2 * q, by ring⟩
  obtain ⟨⟨m, ψ, b, rat⟩, step⟩ := basis K e _ k X w E r _ π hr.two_le s₀ even hπ galois_fixed_matrix_entries cont
    ⟨infinite_place_coefficient_data, fun z => (low 0).2.2.elim fun _ h => h.1 (by simp [z]), fun a => by
      have b₀ : extended_index_type_sieve_bilinear_intersection_axioms (Fin (dim A)) r := (low 0).2.2.choose
      simpa using (low (a - project_to_tail b₀)).2.1 b₀⟩
  obtain ⟨B, c, u, i, mvpoly_eq_sum_monomials_from_support, co⟩ := model _ m ψ s₀ ⟨r ^ 2 * q, mul_assoc ..⟩ b.form (fun F h => by
    obtain ⟨x, rfl, -⟩ := b.finite_rank_spanning_set F h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) rat
  refine iso K A B w i (scheme K B w _ c π hπ (regular K B w E e _ c π fun R _ hR => ?_))
  have key := h_integrality_2 _ _ k _ X W N Q' Q q n κ _ R m ψ tensor_extraction bal (Subring.map_le_iff_le_comap.2 hR.ge) b
  refine ⟨fun P P' x y hx hy nested_aeval_evaluation_map gy => ?_, fun Φ Ψ d l hΦ hΨ rel P x hx nested_aeval_evaluation_map => ?_⟩
  · obtain ⟨⟨a, rfl⟩, a', rfl⟩ := And.intro (mvpoly_eq_sum_monomials_from_support P) (mvpoly_eq_sum_monomials_from_support P')
    obtain ⟨⟨μ, rfl⟩, ν, rfl⟩ := And.intro ((co a).spec_point_scalar_equiv.1 hx) ((co a').spec_point_scalar_equiv.1 hy)
    obtain ⟨ξ, h⟩ := (key a _ (unit_scaling_valuation_equiv.1 nested_aeval_evaluation_map)).1 a' _ (unit_scaling_valuation_equiv.1 gy)
    exact ⟨(Units.mk0 ξ h.1)⁻¹ • (ψ · (a - a')), map_sub u a a' ▸ (co _).spec_point_scalar_equiv.2 ⟨_, rfl⟩, unit_scaling_valuation_equiv.2 h⟩
  obtain ⟨a, rfl⟩ := mvpoly_eq_sum_monomials_from_support P
  obtain ⟨μ, rfl⟩ := (co a).spec_point_scalar_equiv.1 hx
  let f := (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)).comp (germ_image_set w).toSubring.subtype
  have form := homogeneous_poly_eval_weighted_bound b.form f hΦ
  have low : X.minimal_at_v r ((padic_integral_closure E.e).toSubring.map e) ((f π)⁻¹ • fun a => eval₂ f (ψ · a) Φ) := by
    intro j t ht
    choose y int hy using fun i => b.integral i j t ht
    obtain ⟨P, p⟩ := (co (replace_form t)).subset_lemma hy
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    have fix : ∀ (σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)) s, σ.1 (f s) = f s := fun σ s => σ.2 _ (Set.mem_image_of_mem e s.1.2)
    have val : eval₂ f (ψ · (replace_form t)) Φ = e (eval₂ ((algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic).comp (germ_image_set w).toSubring.subtype) y Φ) := by
      rw [eval₂_comp_left, show e ∘ y = (ψ · (replace_form t)) from funext hy, ← RingHom.comp_assoc]
    have lt := p_adic_eval_norm_strict_bound (O := (germ_image_set w).toSubring) (stalk_image_membership_iff E) hπ int (rel P y p)
    exact step _ (fun a => eval₂ f (ψ · a) Φ) ((even.pow_of_ne_zero two_ne_zero).mul_left d) form.1
      (fun σ => eval_fixed_under_action (rat σ) (fix σ) Φ) j t ht _ val lt
  have := (key a _ (unit_scaling_valuation_equiv.1 nested_aeval_evaluation_map)).2 d _ (form.2 _) low
  rw [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul, mul_assoc,
    ← div_eq_inv_mul, mul_comm] at this
  rwa [Units.smul_def, eval_homogeneous_scaling_vanishing_ideal_cone_geometry_2 _ hΦ]

end matrix_quadratic_forms_2
