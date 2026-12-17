import Proofs.transcendence_main_hypotheses
import Proofs.coordinate_height_dichotomy
import Proofs.bounded_presentation_valuation
import Proofs.thue_siegel_growth_bounds
import Proofs.thue_siegel_height_bound
import Proofs.fourier_automorphism_decomp
import Proofs.gauss_sum_transcendence_2
import Proofs.galois_descent_theta_functions
import Proofs.galois_valuation_descent_3

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField

section
variable {L κ σ : Type} [Field L]
theorem adjoin_le_of_subset [CharZero L] (F : Subfield L) {s : Set L} (h : s ⊆ F) {a : L} (ha : a ∈ IntermediateField.adjoin ℚ s) : a ∈ F :=
  (IntermediateField.adjoin_le_iff (T := F.toIntermediateField fun q => SubfieldClass.ratCast_mem F q)).2 h ha
theorem finsupp_of_tuple [CharZero L] [Fintype σ] {T : σ → L} (b : IsTranscendenceBasis ℚ T) : Countable L := by
  have al : Algebra.IsAlgebraic (kernel_sub T) L := b.isAlgebraic_field
  have large_bound_formula : Countable (kernel_sub T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  exact Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (kernel_sub T) L).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem inv_succ_mem_Ioc (A : Subring L) {x : κ → L} {N Y : ℕ} (h : ∀ i, N * x i ∈ A) {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ Y) : N ^ Y * aeval x f ∈ A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine sum_mem fun μ hμ => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((MvPolynomial.le_totalDegree hμ).trans hf)
  rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
    (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h i) _)
theorem monic_poly_scaling_root {x : κ → L} {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : L} (e : p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 x) a = 0) (s : L) :
    ∃ q : Polynomial L, q.Monic ∧ q.natDegree = p.natDegree ∧ q.eval (s * a) = 0 ∧
      ∀ k < q.natDegree, q.coeff k = s * aeval x (p.coeff k) * s ^ (q.natDegree - (k + 1)) := by
  refine ⟨(p.map (eval_ring_hom_transcendence_valuation_bounds_3 x)).scaleRoots s, (Polynomial.monic_scaleRoots_iff s).2 (hp.map _),
    by rw [Polynomial.natDegree_scaleRoots, hp.natDegree_map],
    by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero], fun k h => ?_⟩
  rw [Polynomial.natDegree_scaleRoots] at h ⊢
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h
  rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hr, show k + r + 1 - k = r + 1 by omega,
    show k + r + 1 - (k + 1) = r by omega]
  show aeval x (p.coeff k) * _ = _
  ring
theorem integral_closure_power_membership {x : κ → L} {T : σ → L} {N : ℕ} (h : ∀ i, N * x i ∈ over_element_in_subring T) {a : L} (ha : a ∈ over_element_in_subring x) : ∃ k, N ^ k * a ∈ over_element_in_subring T := by
  obtain ⟨p, hp, e⟩ := mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 ha
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := monic_poly_scaling_root hp e ((N : L) ^ ∑ k ∈ Finset.range p.natDegree, (p.coeff k).totalDegree)
  refine ⟨_, monic_poly_root_in_integral_closure q_bracket_bound (fun k => ?_) ev_negation_identity⟩
  rcases lt_trichotomy k q.natDegree with c | rfl | c
  · rw [four_arg_typed_product k c]
    exact mul_mem (inv_succ_mem_Ioc _ h (Finset.single_le_sum (f := fun k => (p.coeff k).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (pm_identity ▸ c)))) (pow_mem (pow_mem (natCast_mem _ N) _) _)
  · rw [q_bracket_bound.coeff_natDegree]; exact one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt c]; exact zero_mem _
theorem integral_closure_monotone_diophantine_approximation_valuation_3 {x : κ → L} {T : σ → L} (h : ∀ i, x i ∈ integral_closure_with_rationals T) : over_element_in_subring x ≤ integral_closure_with_rationals T :=
  fun _ ha => mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O h1 h2 => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 ha O fun i => mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (h i) O h1 h2
theorem algebraic_integral_closure_preserved [CharZero L] {x : κ → L} (h : ∀ i, IsAlgebraic ℚ (x i)) {a : L} (ha : a ∈ over_element_in_subring x) : IsAlgebraic ℚ a :=
  IsIntegral.isAlgebraic ((den_one_iff_int_mul (algebraMap ℚ L)).2 fun O c => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 ha O fun i => (den_one_iff_int_mul _).1 (h i).isIntegral O c)
theorem approximation_bound_transfer [CharZero L] [Fintype κ] {m X Y Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L} {ev : integral_closure_with_rationals T →+* ℂ}
    (h : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (e : κ → Fin m) {f : MvPolynomial κ ℤ} (hf : integer_matrix_properties f Y (2 ^ Y)) :
    lattice_reindexing_linear_maps T (N ^ Y * aeval (fun c => ξ (e c)) f) (X * Y) (2 ^ (X * Y + (Y + X * Y))) := by
  refine ⟨inv_succ_mem_Ioc _ (fun c => (h.hs (e c)).1) (form_preservation_diophantine.poly_q_is _ f _ _ hf).1, fun φ ρ h1 h2 => ?_⟩
  have a1 := fun c => matrix_quadratic_form_bounds.number_theoretic_transfer.I.xi_i_in_T_span h (e c)
  have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1)) fun c => matrix_quadratic_form_bounds.number_theoretic_transfer.I.norm_xi_bound h φ h1 h2 (e c)
  rw [val_map_mul φ (pow_mem (natCast_mem _ N) _) (aeval_in_subfield _ a1 f), val_map_pow φ (natCast_mem _ N), val_phi_aeval φ a1, val_phi_nat_cast,
    norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc, mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _) (by positivity)
theorem algebraically_independent_extension_iso [CharZero L] [IsAlgClosed L] {T : σ → L} (b : IsTranscendenceBasis ℚ T) {x x' : κ → L}
    (hT : ∀ i, ∃ P : MvPolynomial κ ℤ, aeval x P = T i ∧ aeval x' P = T i)
    (h : ∀ P : MvPolynomial κ ℤ, aeval x P = 0 ↔ aeval x' P = 0) : ∃ (τ : L ≃ₐ[kernel_sub T] L) (E : IntermediateField (kernel_sub T) L),
      (∀ P : MvPolynomial κ ℤ, τ (aeval x P) = aeval x' P ∧ aeval x P ∈ E) ∧
        ∀ a ∈ E, ∃ P Q : MvPolynomial κ ℤ, a = aeval x P / aeval x Q := by
  have al : Algebra.IsAlgebraic (kernel_sub T) L := b.isAlgebraic_field
  have := RingHom.ker_isPrime (eval_ring_hom_transcendence_valuation_bounds_3 x)
  let F := FractionRing (MvPolynomial κ ℤ ⧸ RingHom.ker (eval_ring_hom_transcendence_valuation_bounds_3 x))
  have i_two_ge_one := RingHom.kerLift_injective (eval_ring_hom_transcendence_valuation_bounds_3 x)
  have inv_gamma_mul_eq_one := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker (eval_ring_hom_transcendence_valuation_bounds_3 x)) (f := eval_ring_hom_transcendence_valuation_bounds_3 x') (fun P => (h P).1) fun P => (h P).2
  obtain ⟨α, e1⟩ : ∃ α : F →+* L, ∀ P, α (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x P :=
    ⟨IsFractionRing.lift i_two_ge_one, fun P => IsFractionRing.lift_algebraMap i_two_ge_one _⟩
  obtain ⟨β, e2⟩ : ∃ β : F →+* L, ∀ P, β (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x' P :=
    ⟨IsFractionRing.lift inv_gamma_mul_eq_one, fun P => IsFractionRing.lift_algebraMap inv_gamma_mul_eq_one _⟩
  have hK : ∀ y : kernel_sub T, (y : L) ∈ α.fieldRange := fun y => adjoin_le_of_subset _ (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨P, e, -⟩ := hT i
    exact ⟨_, (e1 P).trans e⟩) y.2
  obtain ⟨ψ, e⟩ := algebraic_extension_properties.ext F L L α β (fun a => (den_one_iff_int_mul α).2 fun O c => (den_one_iff_int_mul (algebraMap (kernel_sub T) L)).1
    (al.isAlgebraic a).isIntegral O fun y => by obtain ⟨z, e⟩ := hK y; exact (congrArg (· ∈ O) e).mp (c z))
    (((RingHom.injective_iff_ker_eq_bot α).1 α.injective).trans_le bot_le)
  have g_inverse_lipschitz : ∀ P, ψ (aeval x P) = aeval x' P := fun P => by rw [← e1, ← e2, ← e]; rfl
  refine ⟨.ofBijective ⟨ψ, fun y => adjoin_le_of_subset (ψ.eqLocusField (RingHom.id L)) ?_ y.2⟩ (Algebra.IsAlgebraic.algHom_bijective _),
    α.fieldRange.toIntermediateField hK, fun P => ⟨g_inverse_lipschitz P, _, e1 P⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨P, a, c⟩ := hT i
    exact (congrArg ψ a.symm).trans ((g_inverse_lipschitz P).trans c)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial κ ℤ ⧸ RingHom.ker (eval_ring_hom_transcendence_valuation_bounds_3 x)) z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨P, Q, by rw [map_div₀, e1, e1]⟩
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {m m₀ l Y : ℕ} {I : index_data_structure C m} {Λ : AuxiliaryDataStructure C ζ m₀ l Y} {L : Type} [Field L] [CharZero L]
  {G : TransferData Λ L} {ξ : Fin m → L}
theorem ring_aut_fixes_primitive_root (z : is_admissible_algebraic_number C ζ) {s : ℂ ≃+* ℂ} (h : s ζ = ζ) : s (C.ζ 3) = C.ζ 3 :=
  adjoin_le_of_subset ((s : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) (Set.singleton_subset_iff.2 h) z.2
theorem factorization_exponent_stability_result (ok : G.base_change_data I ξ) : ∃ p, monic_bounded_coeff_condition p Y ∧ ∀ j a, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 fun c => ξ (I.u j c)) (G.U j a) = 0 := by
  obtain ⟨p, s, h⟩ := Λ.small I.c₀
  refine ⟨p, s, fun j a => G.j.injective ?_⟩
  obtain ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := ok.1.2 j
  have e : G.j.comp (eval_ring_hom_transcendence_valuation_bounds_3 fun c => ξ (I.u j c)) = eval_ring_hom_transcendence_valuation_bounds_3 (proportional_entries_from (C.θ 3) I.c₀ (G.x j)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun c => by simpa [eval_ring_hom_transcendence_valuation_bounds_3] using n0_times_c0_cubed_bound c
  rw [Polynomial.hom_eval₂, map_zero, ok.2 j a, e]
  exact h _ x1 c0_prime_bound a
theorem u_maps_to_tangent_line (ok : G.base_change_data I ξ) (j : Bool) (a : Λ.A) : G.U j a ∈ over_element_in_subring ξ := by
  obtain ⟨p, s, e⟩ := factorization_exponent_stability_result ok
  exact mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun O h => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ⟨p, s.1, e j a⟩) O fun c => h _
theorem real_unit_in_integral_closure {x : Bool → vec_2 D.n ℝ} {S : Fin m → ℂ} (h : shift_le_x I ζ x S) (j : Bool) (a : Λ.A) : Λ.U I.c₀ (x j) a ∈ over_element_in_subring S :=
  u_maps_to_tangent_line (G := ⟨fun j => Λ.U I.c₀ (x j), RingHom.id ℂ, x⟩) ⟨h, fun _ _ => rfl⟩ j a
theorem automorphism_action_on_units (field_automorphism_transfer_instance : field_automorphism_transfer) (z : is_admissible_algebraic_number C ζ) (ok : G.base_change_data I ξ) {s : ℂ ≃+* ℂ} (fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i)) (j : Bool) :
    ∃ g, ∀ a, s (G.j (G.U j a)) = G.j (Λ.iterated_power_tower_bounded_height_finiteness g (G.U j) a) := by
  obtain ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := ok.1.2 j
  have e := fx I.ζ
  rw [show G.j (ξ I.ζ) = ζ from ok.1.1] at e
  obtain ⟨u, mk⟩ := field_automorphism_transfer_instance D C ζ z s I.c₀ _ x1 _ x1 c0_prime_bound e fun c => by rw [← n0_times_c0_cubed_bound c]; exact fx _
  obtain ⟨g, -, h⟩ := Λ.p_adic_main_theorem s _ _ u e mk
  exact ⟨g, fun a => by rw [ok.2 j a, AuxiliaryDataStructure.iterated_power_tower_bounded_height_finiteness, ok.2 j]; exact h I.c₀ a.1 a.2⟩
theorem is_property_preserved_under_ring_hom {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {X X' : ℕ} {y : Fin m → E} (h : Is I X y) (hX : X ≤ X') :
    Is I X' fun i => φ (y i) := by
  obtain ⟨⟨T, a, A, b, c, d⟩, e, f⟩ := h
  exact ⟨⟨T, a, A, b.trans hX, c, fun j => by simpa using congrArg φ (d j)⟩, fun t => ⟨(e t).1.imp fun c h => by
    simpa using congrArg φ h, fun c => by simpa using congrArg φ ((e t).2 c)⟩, fun t T a => by simpa using congrArg φ (f t T a)⟩
theorem bound_monotonicity_diophantine_approximation_valuation_3 {y : vec_2 D.n ℝ} {A B : ℝ} (h : choice_admissibility D y A) (e : A ≤ B) : choice_admissibility D y B :=
  let ⟨U, X, a, b, c, d, f⟩ := h; ⟨U, X, a, b, c, d, f.trans e⟩

end almost_complex_lattice_automorphic.H.U
