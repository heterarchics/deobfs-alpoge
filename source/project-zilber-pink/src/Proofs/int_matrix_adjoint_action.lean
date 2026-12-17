import Proofs.valuation_ring_lift
import Proofs.galois_valuation_descent
import Proofs.adjoint_action_invariance
import Proofs.integral_unit_mod_three
import Proofs.automorphism_sequence_convergence
import Proofs.scalar_mul_congruence
import Proofs.equivariant_homomorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.integer_matrix_ring_homomorphism
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate map_int_to_rat le_pow_base_bound tower_10_pow_100)

section
variable {n : ℕ} {L : structure_alt_jac n} {R R' : Type} [CommRing R] [CommRing R']
variable (R) in
abbrev int_matrix_to_ring_hom : sq_matrix n ℤ →+* sq_matrix n R := (Int.castRingHom R).mapMatrix
theorem ad_single_maps_to_int_matrix (i : Fin n) : ad L R (Pi.single i 1) = int_matrix_to_ring_hom R (L.c i) := by
  simp [ad, Pi.single_apply]
theorem map_ad_map (f : R →+* R') (a : vec_2 n R) : f.mapMatrix (ad L R a) = ad L R' (f ∘ a) := by
  ext j k; simp [ad, Matrix.sum_apply]
theorem int_matrix_map_commutes_with_ring_hom (f : R →+* R') (A : sq_matrix n ℤ) : f.mapMatrix (int_matrix_to_ring_hom R A) = int_matrix_to_ring_hom R' A := Matrix.ext fun i j => map_intCast f (A i j)
theorem int_matrix_map_injective [CharZero R] : Function.Injective (int_matrix_to_ring_hom R : sq_matrix n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem int_matrix_map_congruence {N : ℕ} {A B : sq_matrix n ℤ} (h : (N : R) = 0) (c : congruent_mod_n N A B) : int_matrix_to_ring_hom R A = int_matrix_to_ring_hom R B := by
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (Matrix.ext fun i j => ?_))
  obtain ⟨w, e⟩ := c i j
  show (((A - B) i j : ℤ) : R) = 0
  rw [e, Int.cast_mul, Int.cast_natCast, h, zero_mul]
theorem ad_compat_cast {x : vec_2 n R} (h : ad L R x = 0) : (transpose_relation L ℤ).det • x = 0 := by
  have k : transpose_relation L R *ᵥ x = 0 := funext fun i => by
    have := ad_trace_bilinear_form (L := L) (Pi.single i 1) x
    rwa [h, mul_zero, trace_zero, single_one_dotProduct] at this
  have := congrArg (adjugate (transpose_relation L R) *ᵥ ·) k
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
  rwa [← Int.cast_smul_eq_zsmul R, (Int.cast_det (transpose_relation L ℤ) : ((transpose_relation L ℤ).det : R) = (transpose_relation L R).det)]

theorem index_type_constructor {u u' Δ Δ' : sq_matrix n ℤ} {P : sq_matrix n R} {t c : ℤ} {S : Set (sq_matrix n ℤ)} (h1 : int_matrix_to_ring_hom R (u * u') = int_matrix_to_ring_hom R 1) (h2 : Δ * Δ' = (t * t) • 1)
    (hu : ∀ a, int_matrix_to_ring_hom R (u * ad L ℤ a) = int_matrix_to_ring_hom R (ad L ℤ (u *ᵥ a) * u)) (hd : ∀ a, t • (Δ * ad L ℤ a) = ad L ℤ (Δ *ᵥ a) * Δ)
    (pu : int_matrix_to_ring_hom R u * P = P * int_matrix_to_ring_hom R u) (pd : int_matrix_to_ring_hom R Δ * P = P * int_matrix_to_ring_hom R Δ) (pd' : int_matrix_to_ring_hom R Δ' * P = P * int_matrix_to_ring_hom R Δ')
    (pc : ∀ i, int_matrix_to_ring_hom R (L.c i) * P = P * int_matrix_to_ring_hom R (L.c i)) (hs : ∀ i, c • L.c i ∈ Submodule.span ℤ S)
    (hS : ∀ G ∈ S, ∃ d d' g, G = d * g ∧ int_matrix_to_ring_hom R g * P = int_matrix_to_ring_hom R 1 * P ∧ Δ' * d' = d * Δ' ∧ int_matrix_to_ring_hom R (u * d) * P = int_matrix_to_ring_hom R (d' * u) * P) :
    int_matrix_to_ring_hom R ((c * t * t * (transpose_relation L ℤ).det) • (t • u - Δ)) * P = 0 := by
  have w : int_matrix_to_ring_hom R Δ' * int_matrix_to_ring_hom R u * P = P * int_matrix_to_ring_hom R Δ' * int_matrix_to_ring_hom R u := by rw [mul_assoc, pu, ← mul_assoc, pd']
  have A : ∀ G ∈ Submodule.span ℤ S, int_matrix_to_ring_hom R Δ' * int_matrix_to_ring_hom R u * int_matrix_to_ring_hom R G * P = int_matrix_to_ring_hom R G * (int_matrix_to_ring_hom R Δ' * int_matrix_to_ring_hom R u * P) := fun G m => by
    induction m using Submodule.span_induction with
    | mem G m =>
      obtain ⟨d, d', g, rfl, a, b, e⟩ := hS G m
      have b := congrArg (int_matrix_to_ring_hom R) b
      simp only [map_mul, map_one, one_mul] at a b e ⊢
      linear_combination (norm := noncomm_ring) int_matrix_to_ring_hom R Δ' * int_matrix_to_ring_hom R u * int_matrix_to_ring_hom R d * a + int_matrix_to_ring_hom R Δ' * e + b * (int_matrix_to_ring_hom R u * P) + int_matrix_to_ring_hom R d * w -
        int_matrix_to_ring_hom R d * a * (int_matrix_to_ring_hom R Δ' * int_matrix_to_ring_hom R u) - int_matrix_to_ring_hom R d * int_matrix_to_ring_hom R g * w
    | zero => simp
    | add _ _ _ _ a b => simp only [map_add, mul_add, add_mul, a, b]
    | smul r _ _ a => simp only [map_zsmul, mul_smul_comm, smul_mul_assoc, a]
  have pa : ∀ x, ad L R x * P = P * ad L R x := fun x => by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (pc i)
  have pb : ∀ x, ad L R (P *ᵥ x) = ad L R x * P := fun x => mulVec_injective (funext fun z => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, pa, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie z, mulVec_neg, neg_neg, mulVec_mulVec, pa])
  have h2 := congrArg (int_matrix_to_ring_hom R) h2
  simp only [map_mul, map_one, map_zsmul] at h1 h2
  have q : int_matrix_to_ring_hom R u * P * int_matrix_to_ring_hom R u' = P := by rw [pu, mul_assoc, h1, mul_one]
  have pt : int_matrix_to_ring_hom R (t • u - Δ) * P = P * int_matrix_to_ring_hom R (t • u - Δ) := by
    rw [map_sub, map_zsmul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, pu, pd]
  rw [map_zsmul, smul_mul_assoc, pt]
  ext j i
  have a := A _ (hs i)
  have b := hu (Pi.single i 1)
  have d := congrArg (int_matrix_to_ring_hom R) (hd (Pi.single i 1))
  rw [ad_single_maps_to_int_matrix, show int_matrix_to_ring_hom ℤ (L.c i) = L.c i from rfl] at b d
  simp only [map_mul, map_zsmul] at a b d
  have g : (c * t * t) • ((t • int_matrix_to_ring_hom R (ad L ℤ (u *ᵥ Pi.single i 1)) - int_matrix_to_ring_hom R (ad L ℤ (Δ *ᵥ Pi.single i 1))) * P) = 0 := by
    generalize int_matrix_to_ring_hom R (ad L ℤ (u *ᵥ Pi.single i 1)) = A₁ at b
    generalize int_matrix_to_ring_hom R (ad L ℤ (Δ *ᵥ Pi.single i 1)) = A₂ at d
    linear_combination (norm := skip) t • (int_matrix_to_ring_hom R Δ * a * int_matrix_to_ring_hom R u') - (c * t) • (h2 * (int_matrix_to_ring_hom R u * int_matrix_to_ring_hom R (L.c i) * P * int_matrix_to_ring_hom R u')) -
      (c * t * t * t) • (b * (P * int_matrix_to_ring_hom R u')) - (c * t * t * t) • (A₁ * q) + c • (d * (int_matrix_to_ring_hom R Δ' * int_matrix_to_ring_hom R u * P * int_matrix_to_ring_hom R u')) +
      c • (A₂ * h2 * (int_matrix_to_ring_hom R u * P * int_matrix_to_ring_hom R u')) + (c * t * t) • (A₂ * q)
    simp only [sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  rw [← map_zsmul, ← map_sub, ← ad_smul_linear_bilinear_symplectic_bounds, ← ad_subtractive_simultaneous_diagonalization_lie, ← smul_mulVec, ← sub_mulVec, map_ad_map, ← pb, ad_eq_linear_map, ← map_zsmul] at g
  have := congrFun (ad_compat_cast g) j
  rw [smul_smul, mul_comm, mulVec_single_one] at this
  exact this

theorem flat [IsDomain R] [CharZero R] (P : sq_matrix n R) :
    P ∈ Submodule.span R (int_matrix_to_ring_hom R '' {z | ∀ C, int_matrix_to_ring_hom R C * P = P * int_matrix_to_ring_hom R C → C * z = z * C}) := by
  let W := Submodule.span ℤ (Set.range fun a : Fin n × Fin n => P a.1 a.2)
  have : Module.Finite ℤ W := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  let b := Module.Free.chooseBasis ℤ W
  let w : Fin n → Fin n → W := fun i j => ⟨P i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩
  have e : ∑ t, (b t : R) • int_matrix_to_ring_hom R (of fun i j => b.repr (w i j) t) = P := Matrix.ext fun i j => by
    have := congrArg W.subtype (b.sum_repr (w i j))
    rw [map_sum] at this
    rw [Matrix.sum_apply]
    exact (Finset.sum_congr rfl fun t _ => by simp [mul_comm]).trans this
  have : ∑ t, (b t : R) • int_matrix_to_ring_hom R (of fun i j => b.repr (w i j) t) ∈
      Submodule.span R (int_matrix_to_ring_hom R '' {z | ∀ C, int_matrix_to_ring_hom R C * P = P * int_matrix_to_ring_hom R C → C * z = z * C}) :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun C h => Matrix.ext fun i j => by
      have k : ∑ l, C i l • w l j = ∑ l, C l j • w i l := Subtype.ext (by
        simpa [w, mul_apply, mul_comm] using congrFun₂ h i j)
      simpa [mul_apply, mul_comm] using congrArg (b.repr · t) k, rfl⟩)
  rwa [e] at this
end

variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem scaled_sum_in_span (opaque_theorem_with_five_hypotheses : ad_image_span_condition) {M e : ℕ} (M0 : 0 < M) (block_matrix_type : 3 ∣ M) (e0 : 0 < e) (t : D.stewart_theorem_identity ⊤ D.y₀) : ∃ c : ℤ, c ≠ 0 ∧
    ∀ i, c • D.L.c i ∈ Submodule.span ℤ {G | ∃ γ ∈ D.tag_of M, G = (γ ^ e).1} := by
  let ι : sq_matrix D.n ℤ →ₗ[ℤ] sq_matrix D.n ℚ := (int_matrix_to_ring_hom ℚ).toAddMonoidHom.toIntLinearMap
  have k : ∀ i, ι (D.L.c i) ∈ Submodule.span ℚ (ι '' {G | ∃ γ ∈ D.tag_of M, G = (γ ^ e).1}) := fun i => by
    have := opaque_theorem_with_five_hypotheses D M M0 block_matrix_type t (Pi.single i 1)
    rw [ad_single_maps_to_int_matrix] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨γ, g, rfl⟩
    have := galois_descent_framework.nonintegral_valuation.pow _ γ e e0 fun i j => (Int.natCast_dvd_natCast.2 block_matrix_type).trans ((((field_property_instance D M).1 γ).1 g).2 i j)
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono (fun x m => ?_) this
    obtain ⟨l, rfl⟩ := Submonoid.mem_closure_singleton.1 m
    refine ⟨_, ⟨γ ^ l, pow_mem g l, rfl⟩, ?_⟩
    rw [← pow_mul, ← pow_mul, mul_comm, Units.val_pow_eq_pow_val]
    exact map_pow (int_matrix_to_ring_hom ℚ) _ _
  choose s hs using fun i => multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ (k i)
  refine ⟨∏ i, (s i).1, Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.ne_zero (s i).2, fun i => ?_⟩
  have := hs i
  rw [Submodule.span_image] at this
  obtain ⟨B, m, f⟩ := this
  obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem (fun i => (s i).1) (Finset.mem_univ i)
  rw [g, mul_comm, mul_smul, ← int_matrix_map_injective (R := ℚ) (f.trans (ι.map_smul (s i).1 _).symm)]
  exact Submodule.smul_mem _ _ m

theorem real_cast_bound_at_level {n : ℕ} (A : sq_matrix n ℝ) (x : vec_2 n ℂ) :
    Complex.ofRealHom.mapMatrix A *ᵥ x = 0 ↔ A *ᵥ (fun i => (x i).re) = 0 ∧ A *ᵥ (fun i => (x i).im) = 0 := by
  simp [funext_iff, mulVec, dotProduct, Complex.ext_iff, forall_and]
theorem existence_of_commuting_projection (D : data_bundle_almost_complex_lattice_automorphic) : ∃ (m : ℤ) (P : sq_matrix D.n ℂ), m ≠ 0 ∧ (∀ i j, IsIntegral ℤ (P i j)) ∧ (∀ y ∈ D.X, D.embed_right_real y * P = 0) ∧
    (∀ x, (∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0) → P *ᵥ x = m • x) ∧ (∀ a, int_matrix_to_ring_hom ℂ (ad D.L ℤ a) * P = P * int_matrix_to_ring_hom ℂ (ad D.L ℤ a)) ∧
    ∀ (β β' : sq_matrix D.n ℚ) (t : ℤ) B, D.Hom D β → β * β' = 1 → int_matrix_to_ring_hom ℚ B = t • β → int_matrix_to_ring_hom ℂ B * P = P * int_matrix_to_ring_hom ℂ B := by
  obtain ⟨e, h⟩ := galois_descent_framework.adjoint_action_invariant_subspace.ex D
  have c : ∀ y, D.embed_right_real y = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := fun y => (map_ad_map Complex.ofRealHom y).symm
  choose s s0 hs using fun a : Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 (galois_descent_framework.adjoint_action_invariant_subspace.integrality_transfer_through_injective_map h galois_descent_framework.automorphism_sequence_extension.Z_satisfies_relation a.1 a.2)).exists_integral_multiple
  have k : ∀ B, int_matrix_to_ring_hom ℝ B * e = e * int_matrix_to_ring_hom ℝ B → int_matrix_to_ring_hom ℂ B * Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) =
      Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) * int_matrix_to_ring_hom ℂ B := fun B b => by
    rw [← int_matrix_map_commutes_with_ring_hom Complex.ofRealHom, ← map_mul, ← map_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, b, mul_one, one_mul]
  refine ⟨∏ a, s a, Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)), Finset.prod_ne_zero_iff.2 fun a _ => s0 a, fun i j => ?_,
    fun y hy => ?_, fun x hx => ?_, fun a => k _ ?_, fun β β' t B b i f => k _ ?_⟩
  · obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ (i, j))
    refine IsIntegral.map (Complex.ofRealAm.restrictScalars ℤ) (?_ : IsIntegral ℤ ((∏ a, s a) • ((1 : sq_matrix D.n ℝ) i j - e i j)))
    rw [smul_sub]
    refine .sub (.smul _ ?_) (by rw [g, mul_comm, mul_smul]; exact (hs (i, j)).smul _)
    rw [one_apply]; split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  · rw [c, ← map_mul, mul_smul_comm, show ad D.L ℝ y * (1 - e) = 0 from mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, (h.2 v).2 y hy, zero_mulVec]), smul_zero, map_zero]
  · simp only [c, real_cast_bound_at_level] at hx
    rw [map_zsmul, map_sub, map_one, smul_mulVec, sub_mulVec, one_mulVec, (real_cast_bound_at_level e x).2 ⟨galois_descent_framework.adjoint_action_invariant_subspace.val h (zero_mem _) fun y hy => by
      rw [sub_zero]; exact (hx y hy).1, galois_descent_framework.adjoint_action_invariant_subspace.val h (zero_mem _) fun y hy => by rw [sub_zero]; exact (hx y hy).2⟩, sub_zero]
  · rw [map_ad_map]; exact galois_descent_framework.adjoint_action_invariant_subspace.e_is h _
  · rw [← int_matrix_map_commutes_with_ring_hom (Rat.castHom ℝ), f, map_zsmul, smul_mul_assoc, mul_smul_comm]
    exact congrArg _ (galois_descent_framework.adjoint_action_invariant_subspace.submonoid_element_is_nonsingular h (g := map_to_real_x β) ⟨⟨isUnit_det_of_right_inverse (B := map_to_real_x β') (by rw [← rat_det_mul, i, coe_matrix_one]), hom_equivariance_of_ad b⟩, b.2⟩)

theorem mul_preservation {d : ℕ} {δ : sq_matrix D.n ℚ} (h : multiplier_structure D D d δ) : ∃ Δ Δ' : sq_matrix D.n ℤ, int_matrix_to_ring_hom ℚ Δ = (d : ℤ) • δ ∧ Δ * Δ' = ((d : ℤ) * d) • 1 ∧
    (∀ a, (d : ℤ) • (Δ * ad D.L ℤ a) = ad D.L ℤ (Δ *ᵥ a) * Δ) ∧ (∀ g g', int_matrix_to_ring_hom ℚ g' * δ = δ * int_matrix_to_ring_hom ℚ g → Δ' * g' = g * Δ') ∧
    ∃ β, D.Hom D β ∧ β * δ = 1 ∧ δ * β = 1 ∧ int_matrix_to_ring_hom ℚ Δ' = (d : ℤ) • β := by
  obtain ⟨-, a, β, b, i, i', e⟩ := h
  have k : ∀ α : sq_matrix D.n ℚ, (∀ i j, (d * α i j).den = 1) → ∃ A, int_matrix_to_ring_hom ℚ A = (d : ℤ) • α := fun α z =>
    ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => (Rat.coe_int_num_of_den_eq_one (z i j)).trans (by simp)⟩
  obtain ⟨Δ, f⟩ := k δ fun i j => (e i j).1
  obtain ⟨Δ', f'⟩ := k β fun i j => (e j i).2
  refine ⟨Δ, Δ', f, int_matrix_map_injective (R := ℚ) ?_, fun x => int_matrix_map_injective (R := ℚ) ?_, fun g g' s => int_matrix_map_injective (R := ℚ) ?_, β, b, i, i', f'⟩
  · rw [map_mul, map_zsmul, map_one, f, f', smul_mul_smul_comm, i']
  · rw [map_zsmul, map_mul, map_mul, map_ad_map, map_ad_map, show Int.castRingHom ℚ ∘ (Δ *ᵥ x) = int_matrix_to_ring_hom ℚ Δ *ᵥ (Int.castRingHom ℚ ∘ x) from
      funext fun l => (Int.castRingHom ℚ).map_mulVec Δ x l, f, smul_mulVec, ad_eq_linear_map (_ • _), map_zsmul, smul_mul_assoc, smul_mul_assoc, a.1,
      mul_smul_comm, ad_eq_linear_map]
  · rw [map_mul, map_mul, f', smul_mul_assoc, mul_smul_comm, ← mul_one (int_matrix_to_ring_hom ℚ g'), ← i', ← mul_assoc (int_matrix_to_ring_hom ℚ g'), s, ← mul_assoc, ← mul_assoc, i,
      one_mul]

theorem dvd_map {p : ℕ} (v : transcendental_witness p) (hp : p.Prime) {C : ℤ} (C0 : C ≠ 0) : ∃ s : ℕ, (p : ℂ) ^ s / C ∈ v.V := by
  obtain ⟨s, m, a, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 C0) p hp.ne_one
  have : v.V.valuation C = v.V.valuation (C.natAbs : ℂ) := by obtain ⟨m, rfl | rfl⟩ := C.eq_nat_or_neg <;> simp
  refine ⟨s, (v.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, this, e, Nat.cast_mul, map_mul, cell_lifting_data.T.valuation_of_coprime_natural_number_valuation_galois_descent v.V hp v.lt a, mul_one, Nat.cast_pow]
  exact div_le_one_of_le₀ le_rfl zero_le

theorem main_result_adic_matrix_approximation (opaque_theorem_with_five_hypotheses : ad_image_span_condition) : p_adic_approximation_property_valuation_frobenius_approximation := by
  intro D M e M0 block_matrix_type e0 sc_inv_lam_pow_c
  obtain ⟨c, c0, hs⟩ := scaled_sum_in_span opaque_theorem_with_five_hypotheses M0 block_matrix_type e0 sc_inv_lam_pow_c
  have kappa_injective : (transpose_relation D.L ℤ).det ≠ 0 := fun z => M_nonsingular (R := ℚ) D.mem ((Int.cast_det (transpose_relation D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨(c * (transpose_relation D.L ℤ).det).natAbs, Int.natAbs_pos.2 (mul_ne_zero c0 kappa_injective), fun p v a N₁ i δ u u' hp denominator_bound_bound_expression_positivity H _ _ wf exists_commute => ?_⟩
  obtain ⟨Δ, Δ', f, h2, hd, swap_flag, β, b, i_two_ge_one, inv_gamma_mul_eq_one, f'⟩ := mul_preservation H
  have dg : ∀ d γ : gl_int D.n, γ.1 = d.1 * (d⁻¹ * γ).1 := fun d γ => by rw [← Units.val_mul, mul_inv_cancel_left]
  refine ⟨fun N triangular_action_conditions matrix_conjugate => ?_, fun matrix_conjugate j x xV img_of_X l => ?_⟩
  · have height_bound_implications : N₁ ≠ 0 := fun z => mul_ne_zero c0 kappa_injective (Int.natAbs_eq_zero.1 (by rw [denominator_bound_bound_expression_positivity, z, mul_zero]))
    have K0 := mul_pos triangular_action_conditions (Nat.pos_of_ne_zero height_bound_implications)
    obtain ⟨s, K, nd, eK⟩ := Nat.exists_eq_pow_mul_and_not_dvd K0.ne' p hp.ne_one
    have z : ((N * N₁ : ℕ) : ZMod K) = 0 := by rw [eK, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have := index_type_constructor (P := (1 : sq_matrix D.n (ZMod K))) (int_matrix_map_congruence z (wf.inv _ K0).2) h2 (fun x => int_matrix_map_congruence z (wf.commutator_x _ K0 x).1) hd (by simp) (by simp) (by simp)
      (by simp) hs (by
        rintro _ ⟨γ, g, rfl⟩
        obtain ⟨d, d', m, s, ⟨k, A, q⟩, -⟩ := matrix_conjugate γ g
        refine ⟨d, d', _, dg d _, by rw [int_matrix_map_congruence z (((field_property_instance D _).1 _).1 m.1).2], swap_flag _ _ s, congrArg (· * 1) (int_matrix_map_congruence (ZMod.natCast_self K) fun r r' => ?_)⟩
        rw [pow_zero, mul_one] at q
        have q : (p : ℤ) ^ k • (u (N * N₁) * d.1 - d'.1 * u (N * N₁)) = ((N * N₁ : ℕ) : ℤ) • A := int_matrix_map_injective (R := ℚ) (by
          rw [map_zsmul, map_zsmul, map_sub, map_mul, map_mul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow,
            Int.cast_natCast, Int.cast_natCast]; exact q)
        refine (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 nd).symm).pow_right.dvd_of_dvd_mul_left (?_ : _ ∣ (p : ℤ) ^ k * _)
        rw [show (p : ℤ) ^ k * _ = ((N * N₁ : ℕ) : ℤ) * A r r' from congrFun₂ q r r']
        exact (Int.natCast_dvd_natCast.2 (Dvd.intro_left _ eK.symm)).mul_right _)
    rw [mul_one] at this
    have w : ∀ r r', (N : ℤ) ∣ (p : ℤ) ^ (s + a + i + i) * (Δ r r' - p ^ i * u N r r') := fun r r' => by
      have y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).1 (congrFun₂ this r r')
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Nat.cast_pow] at y
      have one_le_y_x : c * (transpose_relation D.L ℤ).det ∣ (p : ℤ) ^ a * N₁ := Int.natAbs_dvd.1 (by rw [denominator_bound_bound_expression_positivity]; simp)
      obtain ⟨o, one_le_y_x⟩ := one_le_y_x
      obtain ⟨o', y⟩ := y
      obtain ⟨h_compat_residue, y2⟩ := (wf.galois_equivariant_pair_implies_approx_sequence N _ K0 (Dvd.intro _ rfl)).1 r r'
      rw [Matrix.sub_apply] at y2
      have eK : (N : ℤ) * N₁ = p ^ s * K := by exact_mod_cast eK
      refine ⟨-(o * o') - p ^ (s + a + i + i) * p ^ i * h_compat_residue, mul_left_cancel₀ (Int.natCast_ne_zero.2 height_bound_implications) ?_⟩
      linear_combination (-(p : ℤ) ^ s * o) * y - p ^ s * p ^ i * p ^ i * (p ^ i * u (N * N₁) r r' - Δ r r') * one_le_y_x + o * o' * eK -
        N₁ * p ^ (s + a + i + i) * p ^ i * y2
    choose A w using w
    refine ⟨s + a + i + i + i, of A, Matrix.ext fun r r' => ?_⟩
    have w := congrArg (Int.cast : ℤ → ℚ) (w r r')
    have f : (Δ r r' : ℚ) = p ^ i * δ r r' := (congrFun₂ f r r').trans (by simp)
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_apply, of_apply]
    push_cast at w
    linear_combination w - p ^ (s + a + i + i) * f
  obtain ⟨m, Q, m0, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := existence_of_commuting_projection D
  have t0 : ((p ^ i : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (pow_pos hp.pos i).ne'
  have C0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero c0 t0) t0) kappa_injective) t0) m0
  obtain ⟨s, e2_matrix_product⟩ := dvd_map v hp C0
  choose P₀ eisenstein_e2 using fun r r' => IsIntegrallyClosed.algebraMap_eq_of_integral ((q_bracket_bound r r').tower_top (A := v.V))
  obtain ⟨P, rfl⟩ : ∃ P : sq_matrix D.n v.V, v.V.subtype.mapMatrix P = Q := ⟨of P₀, Matrix.ext eisenstein_e2⟩
  let q := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ (j + s)})
  have eisenstein_lambert_series := pow_pos hp.pos (j + s)
  have z : ((p ^ (j + s) : ℕ) : v.V ⧸ Ideal.span {(p : v.V) ^ (j + s)}) = 0 := by
    rw [← map_natCast q, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have gamma_in_level3_implies : ∀ B, int_matrix_to_ring_hom _ B * q.mapMatrix P = 0 ↔ ∀ r r', ∃ w ∈ v.V, (int_matrix_to_ring_hom ℂ B * v.V.subtype.mapMatrix P) r r' = p ^ (j + s) * w := fun B => by
    rw [← int_matrix_map_commutes_with_ring_hom q, ← map_mul, ← int_matrix_map_commutes_with_ring_hom v.V.subtype, ← map_mul, ← Matrix.ext_iff]
    refine forall₂_congr fun r r' => (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton).trans
      ⟨fun ⟨w, e⟩ => ⟨w, w.2, (congrArg v.V.subtype e).trans (by simp)⟩, fun ⟨w, a, e⟩ => ⟨⟨w, a⟩, Subtype.ext (e.trans (by simp))⟩⟩
  have off : ∀ A B, bounded_prime_predicate v D (j + s) (int_matrix_to_ring_hom ℚ A) (int_matrix_to_ring_hom ℚ B) → int_matrix_to_ring_hom _ A * q.mapMatrix P = int_matrix_to_ring_hom _ B * q.mapMatrix P := fun A B o => by
    rw [← sub_eq_zero, ← sub_mul, ← map_sub, gamma_in_level3_implies]
    intro r r'
    have := o (fun k => P k r') (fun k => (P k r').2) (fun y hy => funext fun k => congrFun₂ (pm_identity y hy) k r') r
    rwa [← map_sub, show le_pow_base_bound (int_matrix_to_ring_hom ℚ (A - B)) = int_matrix_to_ring_hom ℂ (A - B) from int_matrix_map_commutes_with_ring_hom (Rat.castHom ℂ) _] at this
  have up : ∀ B, int_matrix_to_ring_hom ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * int_matrix_to_ring_hom ℂ B → int_matrix_to_ring_hom _ B * P = P * int_matrix_to_ring_hom _ B := fun B h =>
    Matrix.map_injective v.V.subtype_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by rwa [map_mul, map_mul, int_matrix_map_commutes_with_ring_hom])
  have bounded_of_succ : ∀ B, int_matrix_to_ring_hom ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * int_matrix_to_ring_hom ℂ B → int_matrix_to_ring_hom _ B * q.mapMatrix P = q.mapMatrix P * int_matrix_to_ring_hom _ B :=
    fun B h => by rw [← int_matrix_map_commutes_with_ring_hom q, ← map_mul, up B h, map_mul]
  have pu : ∀ X ∈ Submodule.span v.V (int_matrix_to_ring_hom v.V '' {z | ∀ C, int_matrix_to_ring_hom v.V C * P = P * int_matrix_to_ring_hom v.V C → C * z = z * C}),
      int_matrix_to_ring_hom _ (u (p ^ (j + s))) * q.mapMatrix X = q.mapMatrix X * int_matrix_to_ring_hom _ (u (p ^ (j + s))) := fun X h => by
    induction h using Submodule.span_induction with
    | mem X h =>
      obtain ⟨Z, h, rfl⟩ := h
      rw [int_matrix_map_commutes_with_ring_hom, ← map_mul, ← map_mul, int_matrix_map_congruence z (exists_commute Z (fun x => (h _ (up _ (four_arg_typed_product x))).symm) _ eisenstein_lambert_series)]
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, mul_add, add_mul, a, b]
    | smul r X _ a =>
      rw [show q.mapMatrix (r • X) = q r • q.mapMatrix X from Matrix.ext fun k k' => map_mul q r (X k k'), mul_smul_comm, smul_mul_assoc, a]
  have := (gamma_in_level3_implies _).1 (index_type_constructor (int_matrix_map_congruence z (wf.inv _ eisenstein_lambert_series).2) h2 (fun x => int_matrix_map_congruence z (wf.commutator_x _ eisenstein_lambert_series x).1) hd (pu _ (flat P)) (bounded_of_succ _ (field_extension_rational_function_closure _ _ _ _ H.2.1 inv_gamma_mul_eq_one f))
    (bounded_of_succ _ (field_extension_rational_function_closure _ _ _ _ b i_two_ge_one f')) (fun k => bounded_of_succ _ (by have := four_arg_typed_product (Pi.single k 1); rwa [ad_single_maps_to_int_matrix] at this)) hs (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨d, d', m, s, -, o⟩ := matrix_conjugate (j + s) γ g
      rw [one_mul] at o
      exact ⟨d, d', _, dg d _, off _ _ (by rw [map_one]; exact m.2), swap_flag _ _ s, off _ _ (by rw [map_mul, map_mul]; exact o)⟩)) l
  choose w embed_torsion_mem embed_torsion using this
  choose B eB using (wf.galois_equivariant_pair_implies_approx_sequence (p ^ j) _ eisenstein_lambert_series (pow_dvd_pow p (Nat.le_add_right j s))).1 l
  have y : ((int_matrix_to_ring_hom ℂ ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (transpose_relation D.L ℤ).det) • (((p ^ i : ℕ) : ℤ) • u (p ^ (j + s)) - Δ)) *
      v.V.subtype.mapMatrix P) *ᵥ x) l = p ^ (j + s) * ∑ r, w r * x r := by
    simp only [mulVec, dotProduct, embed_torsion]
    simp only [Finset.mul_sum, mul_assoc]
  rw [← mulVec_mulVec, ev_negation_identity x img_of_X, mulVec_smul, map_zsmul, map_sub, map_zsmul, ← int_matrix_map_commutes_with_ring_hom (Rat.castHom ℂ) Δ, f, map_zsmul, ← smul_sub, smul_smul,
    smul_mulVec, smul_smul, mul_comm m, Pi.smul_apply, zsmul_eq_mul, sub_mulVec, Pi.sub_apply] at y
  have y' : (int_matrix_to_ring_hom ℂ (u (p ^ j) - u (p ^ (j + s))) *ᵥ x) l = p ^ j * ∑ r, B r * x r := by
    simp [mulVec, dotProduct, eB, Finset.mul_sum, mul_assoc, -Matrix.sub_apply, -map_sub]
  rw [map_sub, sub_mulVec, Pi.sub_apply] at y'
  refine ⟨_, sub_mem (neg_mem (mul_mem e2_matrix_product (sum_mem (t := Finset.univ) fun r _ => mul_mem (embed_torsion_mem r) (xV r))))
    (sum_mem (t := Finset.univ) fun r _ => mul_mem (intCast_mem _ (B r)) (xV r)), ?_⟩
  rw [show le_pow_base_bound (δ - map_int_to_rat (u (p ^ j))) = (Rat.castHom ℂ).mapMatrix δ - int_matrix_to_ring_hom ℂ (u (p ^ j)) from (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans
    (congrArg _ (int_matrix_map_commutes_with_ring_hom (Rat.castHom ℂ) _)), sub_mulVec, Pi.sub_apply]
  have C0 := Int.cast_ne_zero (α := ℂ).2 C0
  generalize ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (transpose_relation D.L ℤ).det * (p ^ i : ℕ) * m : ℤ) : ℂ) = C at y C0
  linear_combination -C⁻¹ * y - y' + (((int_matrix_to_ring_hom ℂ (u (p ^ (j + s)))) *ᵥ x) l - ((Rat.castHom ℂ).mapMatrix δ *ᵥ x) l) * inv_mul_cancel₀ C0

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.integer_matrix_ring_homomorphism
