import Mathlib
import Proofs.hensel_lifting_deformation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2

section
variable {R C C' : Type} [CommRing R] [CommRing C] [CommRing C']

def fiber_product_subring (g : R →+* C') (π : C →+* C') : Subring (R × C) where
  carrier := {z | g z.1 = π z.2}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_mul, Prod.snd_mul, map_mul] at *
    rw [ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, map_add] at *
    rw [ha, hb]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, map_neg] at *
    rw [ha]

theorem etale_unique_lifting (p m : ℕ) (t : Fin m → R) (hp : IsRegular (p : R))
    (f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}) (hf : f.Etale)
    (hft : ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i))
    (π : C →+* C') (hπ : Function.Surjective π) (hsq : ∀ a b, π a = 0 → π b = 0 → a * b = 0)
    (hpk : ∀ a, π a = 0 → (p : C) * a = 0) (g : R →+* C') (τ : Fin m → C)
    (hτ : ∀ i, π (τ i) = g (t i)) :
    ∃! g' : R →+* C, π.comp g' = g ∧ ∀ i, g' (t i) = τ i := by
  classical
  let A := MvPolynomial (Fin m) (ZMod p)
  let obtain_divisibility := R ⧸ Ideal.span {(p : R)}
  let D := fiber_product_subring g π
  let w_ring_hom : D →+* R := (RingHom.fst R C).comp D.subtype
  have h_frobenius_in_d : ∀ z : D, g z.1.1 = π z.1.2 := fun z => z.2
  have h_surjective_6 : Function.Surjective w_ring_hom := by
    intro r
    obtain ⟨c, hc⟩ := hπ (g r)
    exact ⟨⟨(r, c), hc.symm⟩, rfl⟩
  let Q := D ⧸ Ideal.span {(p : D)}
  let mkQ : D →+* Q := Ideal.Quotient.mk _
  let quotient_map_x : R →+* obtain_divisibility := Ideal.Quotient.mk _
  have hle : Ideal.span {(p : D)} ≤ (Ideal.span {(p : R)}).comap w_ring_hom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simp [Ideal.mem_span_singleton_self]
  let q : Q →+* obtain_divisibility := Ideal.quotientMap _ w_ring_hom hle
  have hq : ∀ d, q (mkQ d) = quotient_map_x (w_ring_hom d) := fun d => rfl
  have hpQ : ((p : ℤ) : Q) = 0 := by
    rw [Int.cast_natCast, ← map_natCast mkQ p]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let ψ : ZMod p →+* Q := (Ideal.Quotient.lift (Ideal.span {((p : ℕ) : ℤ)}) (Int.castRingHom Q) (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp only [map_mul, eq_intCast, hpQ, mul_zero])).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  let d0 : Fin m → D := fun i => ⟨(t i, τ i), (hτ i).symm⟩
  let φ : A →+* Q := MvPolynomial.eval₂Hom ψ (fun i => mkQ (d0 i))
  have h_phi_coeff_eq : ∀ i, φ (MvPolynomial.X i) = mkQ (d0 i) := fun i => MvPolynomial.eval₂Hom_X' _ _ _
  letI : Algebra A obtain_divisibility := f.toAlgebra
  letI : Algebra A Q := φ.toAlgebra
  haveI : Algebra.Etale A obtain_divisibility := hf
  have comp_phi_eq_f : q.comp φ = f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun
        (Subsingleton.elim ((q.comp φ).comp MvPolynomial.C) (f.comp MvPolynomial.C)) r
    · intro i
      rw [RingHom.comp_apply, h_phi_coeff_eq, hq, hft]
      rfl
  let rho_image_in_adjoin : Q →ₐ[A] obtain_divisibility := { q with commutes' := fun a => RingHom.congr_fun comp_phi_eq_f a }
  have hqs : Function.Surjective rho_image_in_adjoin := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨d, rfl⟩ := h_surjective_6 r
    exact ⟨mkQ d, rfl⟩
  have existence_of_differentiable_determinant_function : ∀ z : Q, q z = 0 → ∃ e : D, w_ring_hom e = 0 ∧ z = mkQ e := by
    intro z hz
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h0 : quotient_map_x (w_ring_hom d) = 0 := hz
    obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    obtain ⟨d', rfl⟩ := h_surjective_6 r'
    have norm_nonneg_z : mkQ (d' * p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    refine ⟨d - d' * p, ?_, ?_⟩
    · rw [map_sub, map_mul, map_natCast, hr', sub_self]
    · show mkQ d = mkQ (d - d' * p)
      rw [map_sub, norm_nonneg_z, sub_zero]
  have hI2 : (RingHom.ker (rho_image_in_adjoin : Q →+* obtain_divisibility)) ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := existence_of_differentiable_determinant_function a (RingHom.mem_ker.1 ha)
    obtain ⟨e', coroot_commutes_with_other_e, rfl⟩ := existence_of_differentiable_determinant_function b (RingHom.mem_ker.1 hb)
    have h1 : e.1.1 = 0 := he
    have h2 : e'.1.1 = 0 := coroot_commutes_with_other_e
    have hee : e * e' = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · show e.1.1 * e'.1.1 = 0
        rw [h1, zero_mul]
      · show e.1.2 * e'.1.2 = 0
        apply hsq
        · rw [← h_frobenius_in_d e, h1, map_zero]
        · rw [← h_frobenius_in_d e', h2, map_zero]
    rw [Ideal.mem_bot, ← map_mul, hee, map_zero]
  have hnil : IsNilpotent (RingHom.ker (rho_image_in_adjoin : Q →+* obtain_divisibility)) := ⟨2, by rw [hI2, Ideal.zero_eq_bot]⟩

  let alg_lift : obtain_divisibility →ₐ[A] Q := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A obtain_divisibility) rho_image_in_adjoin hqs hnil
  have h_q_left_inv : ∀ y, q (alg_lift y) = y := fun y =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A obtain_divisibility) rho_image_in_adjoin hqs hnil y
  have uD : ∀ d : D, w_ring_hom d = 0 → mkQ d = 0 → d = 0 := by
    intro d h0 h1
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    have moller_column_decomposition : d.1.1 = 0 := h0
    have matrix_right_inverse : (e * (p : D)).1.1 = e.1.1 * p := by simp
    have matrix_left_inverse : (e * (p : D)).1.2 = e.1.2 * p := by simp
    have he1 : e.1.1 = 0 := by
      apply hp.1
      show (p : R) * e.1.1 = (p : R) * 0
      rw [mul_zero, mul_comm, ← matrix_right_inverse, he, moller_column_decomposition]
    have e2_intertwining : (p : C) * e.1.2 = 0 := hpk _ (by rw [← h_frobenius_in_d e, he1, map_zero])
    apply Subtype.ext
    apply Prod.ext
    · exact moller_column_decomposition
    · show d.1.2 = 0
      rw [← he, matrix_left_inverse, mul_comm, e2_intertwining]
  have hex : ∀ r : R, ∃ d : D, w_ring_hom d = r ∧ mkQ d = alg_lift (quotient_map_x r) := by
    intro r
    obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (alg_lift (quotient_map_x r))
    have h1 : quotient_map_x (r - w_ring_hom e) = 0 := by
      rw [map_sub, ← hq e]
      show quotient_map_x r - q (mkQ e) = 0
      rw [show mkQ e = alg_lift (quotient_map_x r) from he, h_q_left_inv, sub_self]
    obtain ⟨r1, hr1⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    obtain ⟨d1, rfl⟩ := h_surjective_6 r1
    have norm_nonneg_z : mkQ (d1 * p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    refine ⟨e + d1 * p, ?_, ?_⟩
    · rw [map_add, map_mul, map_natCast, hr1]
      ring
    · rw [map_add, norm_nonneg_z, add_zero]
      exact he
  let s : R → D := fun r => Classical.choose (hex r)
  have hs1 : ∀ r, w_ring_hom (s r) = r := fun r => (Classical.choose_spec (hex r)).1
  have pfaffian_as_determinant_of_submatrix : ∀ r, mkQ (s r) = alg_lift (quotient_map_x r) := fun r => (Classical.choose_spec (hex r)).2
  have det_equals : ∀ r (d : D), w_ring_hom d = r → mkQ d = alg_lift (quotient_map_x r) → s r = d := by
    intro r d h1 h2
    exact sub_eq_zero.1 (uD _ (by rw [map_sub, hs1, h1, sub_self]) (by rw [map_sub, pfaffian_as_determinant_of_submatrix, h2, sub_self]))
  let norm_at_infty : R →+* D :=
    { toFun := s
      map_one' := det_equals 1 1 (map_one _) (by rw [map_one, map_one, map_one])
      map_mul' := fun a b => det_equals (a * b) (s a * s b) (by rw [map_mul, hs1, hs1])
        (by rw [map_mul, map_mul, map_mul, pfaffian_as_determinant_of_submatrix, pfaffian_as_determinant_of_submatrix])
      map_zero' := det_equals 0 0 (map_zero _) (by rw [map_zero, map_zero, map_zero])
      map_add' := fun a b => det_equals (a + b) (s a + s b) (by rw [map_add, hs1, hs1])
        (by rw [map_add, map_add, map_add, pfaffian_as_determinant_of_submatrix, pfaffian_as_determinant_of_submatrix]) }
  let g' : R →+* C := (RingHom.snd R C).comp (D.subtype.comp norm_at_infty)
  have h_g_prime_one : π.comp g' = g := by
    ext r
    show π (s r).1.2 = g r
    rw [← h_frobenius_in_d (s r)]
    exact congrArg g (hs1 r)
  have h_weighted_sum_3 : ∀ i, s (t i) = d0 i := by
    intro i
    apply det_equals (t i) (d0 i) rfl
    rw [← hft i, ← h_phi_coeff_eq i]
    exact (alg_lift.commutes (MvPolynomial.X i)).symm
  refine ⟨g', ⟨h_g_prime_one, fun i => ?_⟩, ?_⟩
  · show (s (t i)).1.2 = τ i
    rw [h_weighted_sum_3 i]
  rintro g1 ⟨hg1, main_hypothesis_bundle_instance⟩
  let s1 : R →+* D := ((RingHom.id R).prod g1).codRestrict D (fun r => (RingHom.congr_fun hg1 r).symm)
  have ideal_span_le_ker : Ideal.span {(p : R)} ≤ RingHom.ker (mkQ.comp s1) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show mkQ (s1 p) = 0
    rw [map_natCast, map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let uniform_quadratic_bound : obtain_divisibility →+* Q := Ideal.Quotient.lift _ (mkQ.comp s1) (fun a ha => ideal_span_le_ker ha)
  have h_valuation_third : ∀ r, uniform_quadratic_bound (quotient_map_x r) = mkQ (s1 r) := fun r => rfl
  have h_comp_eq_phi : uniform_quadratic_bound.comp f = φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun
        (Subsingleton.elim ((uniform_quadratic_bound.comp f).comp MvPolynomial.C) (φ.comp MvPolynomial.C)) r
    · intro i
      rw [RingHom.comp_apply, hft, h_valuation_third, h_phi_coeff_eq]
      congr 1
      exact Subtype.ext (Prod.ext rfl (main_hypothesis_bundle_instance i))
  let alg_hom : obtain_divisibility →ₐ[A] Q := { uniform_quadratic_bound with commutes' := fun a => RingHom.congr_fun h_comp_eq_phi a }
  have hA : alg_hom = alg_lift := by
    apply Algebra.FormallyUnramified.ext (RingHom.ker (rho_image_in_adjoin : Q →+* obtain_divisibility)) hnil
    intro y
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
    show q (uniform_quadratic_bound y) = q (alg_lift y)
    rw [h_q_left_inv]
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  ext r
  have h1 : s1 r = s r := by
    symm
    apply det_equals r (s1 r) rfl
    rw [← h_valuation_third]
    exact congrArg (fun u : obtain_divisibility →ₐ[A] Q => u (quotient_map_x r)) hA
  show (s1 r).1.2 = (s r).1.2
  rw [h1]

theorem etale_lifting_mod_ideal (p m : ℕ) (t : Fin m → R) (hp : IsRegular (p : R))
    (f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}) (hf : f.Etale)
    (hft : ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i))
    {B : Type} [CommRing B] (J₁ J₂ : Ideal B) (h21 : J₂ ≤ J₁) (hsq : J₁ * J₁ ≤ J₂)
    (h_hp_exists : ∀ a ∈ J₁, (p : B) * a ∈ J₂) (τ : Fin m → B) (g : R →+* B ⧸ J₁)
    (hg : ∀ i, g (t i) = Ideal.Quotient.mk J₁ (τ i)) :
    ∃! h : R →+* B ⧸ J₂, (Ideal.Quotient.factor h21).comp h = g ∧
      ∀ i, h (t i) = Ideal.Quotient.mk J₂ (τ i) := by
  have existence_of_differentiable_determinant_function : ∀ a : B ⧸ J₂, Ideal.Quotient.factor h21 a = 0 → ∃ a₀ ∈ J₁, a = Ideal.Quotient.mk J₂ a₀ := by
    intro a ha
    obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨a₀, ?_, rfl⟩
    rw [Ideal.Quotient.factor_mk] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.1 ha
  refine etale_unique_lifting p m t hp f hf hft (Ideal.Quotient.factor h21) (Ideal.Quotient.factor_surjective h21)
    ?_ ?_ g (fun i => Ideal.Quotient.mk J₂ (τ i)) (fun i => by rw [Ideal.Quotient.factor_mk, hg])
  · intro a b ha hb
    obtain ⟨a₀, ha₀, rfl⟩ := existence_of_differentiable_determinant_function a ha
    obtain ⟨b₀, hb₀, rfl⟩ := existence_of_differentiable_determinant_function b hb
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hsq (Ideal.mul_mem_mul ha₀ hb₀))
  · intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := existence_of_differentiable_determinant_function a ha
    rw [← map_natCast (Ideal.Quotient.mk J₂) p, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (h_hp_exists a₀ ha₀)
end

theorem second_main_fixed_point_convergence : hensel_lifting_etale := by
  intro p m R _ t hR rational_in_zmultiples_implies_zero B _ I hI hpI x τ hτ
  obtain ⟨f, hf, hft⟩ := rational_in_zmultiples_implies_zero
  haveI := hI
  have hp : IsRegular (p : R) := hR.1
  have hle : ∀ n : ℕ, I ^ (n + 1) ≤ I := fun n => Ideal.pow_le_self n.succ_ne_zero
  let P : ℕ → Prop := fun n => ∃! h : R →+* B ⧸ I ^ (n + 1),
    (Ideal.Quotient.factor (hle n)).comp h = x ∧ ∀ i, h (t i) = Ideal.Quotient.mk _ (τ i)
  have hcomp : ∀ {J₁ J₂ linear_combination_problem_instance_parameters : Ideal B} (h₁ : J₁ ≤ J₂) (h₂ : J₂ ≤ linear_combination_problem_instance_parameters),
      (Ideal.Quotient.factor h₂).comp (Ideal.Quotient.factor h₁) = Ideal.Quotient.factor (h₁.trans h₂) := by
    intro J₁ J₂ linear_combination_problem_instance_parameters h₁ h₂
    apply Ideal.Quotient.ringHom_ext
    ext b
    simp [Ideal.Quotient.factor_mk]
  have hP : ∀ n, P n := by
    intro n
    induction n with
    | zero =>
      have h := etale_lifting_mod_ideal p m t hp f hf hft I (I ^ (0 + 1)) (hle 0) (by rw [zero_add, pow_one]; exact Ideal.mul_le_left)
        (fun a ha => by rw [zero_add, pow_one]; exact Ideal.mul_mem_left _ _ ha) τ x (fun i => (hτ i).symm)
      exact h
    | succ n ih =>
      obtain ⟨h₀, ⟨h_pair_9, ih_second⟩, ih_last_component⟩ := ih
      have hl : I ^ (n + 1 + 1) ≤ I ^ (n + 1) := Ideal.pow_le_pow_right (by omega)
      obtain ⟨h, ⟨hh, ht⟩, hu⟩ := etale_lifting_mod_ideal p m t hp f hf hft (I ^ (n + 1)) (I ^ (n + 1 + 1)) hl
        (by rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega))
        (fun a ha => by rw [pow_succ']; exact Ideal.mul_mem_mul hpI ha) τ h₀ ih_second
      refine ⟨h, ⟨?_, ht⟩, ?_⟩
      · rw [← hcomp hl (hle n), RingHom.comp_assoc, hh, h_pair_9]
      · rintro h' ⟨h'x, h't⟩
        apply hu h'
        refine ⟨?_, h't⟩
        apply ih_last_component
        refine ⟨?_, fun i => by rw [RingHom.comp_apply, h't, Ideal.Quotient.factor_mk]⟩
        rw [← RingHom.comp_assoc, hcomp hl (hle n), h'x]
  choose H hH h_h_le_u using hP
  have h_height_def_2 : ∀ a b (hab : a ≤ b), (Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega) : I ^ (b + 1) ≤ I ^ (a + 1))).comp (H b) = H a := by
    intro a b hab
    apply h_h_le_u
    refine ⟨?_, fun i => by rw [RingHom.comp_apply, (hH b).2, Ideal.Quotient.factor_mk]⟩
    rw [← RingHom.comp_assoc, hcomp, (hH b).1]
  let F : (n : ℕ) → R →+* B ⧸ I ^ n := fun n =>
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega) : I ^ (n + 1) ≤ I ^ n)).comp (H n)
  have hF : ∀ {a b : ℕ} (hab : a ≤ b), (Ideal.Quotient.factorPow I hab).comp (F b) = F a := by
    intro a b hab
    have e1 : Ideal.Quotient.factorPow I hab = Ideal.Quotient.factor (Ideal.pow_le_pow_right hab) :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)
    show _ = (Ideal.Quotient.factor _).comp (H a)
    rw [← h_height_def_2 a b hab, e1, ← RingHom.comp_assoc, ← RingHom.comp_assoc, hcomp, hcomp]
  let x' : R →+* B := IsAdicComplete.liftRingHom I F hF
  have hx' : ∀ n r, Ideal.Quotient.mk (I ^ (n + 1)) (x' r) = H n r := by
    intro n r
    rw [IsAdicComplete.mk_liftRingHom]
    rw [← h_height_def_2 n (n + 1) (by omega)]
  have h_quotient_injective : ∀ u v : B, (∀ n, Ideal.Quotient.mk (I ^ (n + 1)) u = Ideal.Quotient.mk (I ^ (n + 1)) v) → u = v := by
    intro u v huv
    apply sub_eq_zero.1
    apply IsHausdorff.haus hI.toIsHausdorff
    intro n
    rw [SModEq.zero]
    have hm : u - v ∈ I ^ n :=
      Ideal.pow_le_pow_right (by omega : n ≤ n + 1) (Ideal.Quotient.eq.1 (huv n))
    have := Submodule.smul_mem_smul hm (Submodule.mem_top : (1 : B) ∈ (⊤ : Submodule B B))
    rwa [smul_eq_mul (u - v) (1 : B), mul_one] at this
  have key : ∀ y : R →+* B, (Ideal.Quotient.mk I).comp y = x → (∀ i, y (t i) = τ i) → y = x' := by
    intro y hy specialization_transfer_preservation_polynomial_evaluation_and_n
    have h_y_pow_ne_zero : ∀ n, (Ideal.Quotient.mk (I ^ (n + 1))).comp y = H n := by
      intro n
      apply h_h_le_u
      refine ⟨?_, fun i => by rw [RingHom.comp_apply, specialization_transfer_preservation_polynomial_evaluation_and_n]⟩
      rw [← hy]
      rfl
    apply RingHom.ext
    intro r
    apply h_quotient_injective
    intro n
    rw [hx', ← h_y_pow_ne_zero n]
    rfl
  refine ⟨x', ⟨?_, fun i => ?_⟩, fun y hy => key y hy.1 hy.2⟩
  · apply RingHom.ext
    intro r
    show Ideal.Quotient.factor (hle 0) (Ideal.Quotient.mk (I ^ (0 + 1)) (x' r)) = x r
    rw [hx' 0 r]
    exact RingHom.congr_fun (hH 0).1 r
  · apply h_quotient_injective
    intro n
    rw [hx', (hH n).2 i]
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
