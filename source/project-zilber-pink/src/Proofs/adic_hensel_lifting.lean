import Proofs.etale_adic_domain

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Filter PowerSeries Matrix Nat
variable {R S A n : Type} [CommRing R] [CommRing S] [CommRing A] [Fintype n] [DecidableEq n] {m p : ℕ} {η : R →+* S} {h : R}
  {t t' : Fin m → R} {I J : Ideal A} {x x' : R →+* A}

theorem adic_hensel_unique_solution [IsAdicComplete I A] (G : (n → A) → n → A) {L : Matrix n n A} (hL : IsUnit L.det) (h0 : ∀ i, G 0 i ∈ I)
    (h : ∀ k u z, (∀ i, u i ∈ I) → (∀ i, z i ∈ I ^ (k + 1)) → ∀ i, (G (u + z) - G u - L *ᵥ z) i ∈ I ^ (k + 2)) :
    ∃! u, (∀ i, u i ∈ I) ∧ G u = 0 := by
  classical
  have a : ∀ v i, ((if ∀ i, v i ∈ I then G v else L *ᵥ v) - L *ᵥ v) i ∈ I := fun v i => by
    split_ifs with c
    · simpa [sub_right_comm _ (G 0 i)] using add_mem
        (Ideal.pow_le_self two_ne_zero (h 0 0 v (fun _ => zero_mem _) (by simpa using c) i)) (h0 i)
    · simp
  refine (existsUnique_congr fun u => ?_).1 (hensel_unique_root (I := I) (fun v => if ∀ i, v i ∈ I then G v else L *ᵥ v) hL fun k u z s i => ?_)
  · split_ifs with c
    · exact (and_iff_right c).symm
    · refine iff_of_false (fun e => c ?_) fun e => c e.1
      rw [← one_mulVec u, ← nonsing_inv_mul _ hL, ← mulVec_mulVec, e]; simp
  cases k with
  | zero =>
    rw [zero_add, pow_one]
    convert sub_mem (a (u + z) i) (a u i) using 1
    simp only [mulVec_add, Pi.sub_apply, Pi.add_apply]; ring
  | succ k =>
    have e : (∀ i, (u + z) i ∈ I) ↔ ∀ i, u i ∈ I := forall_congr' fun i =>
      I.add_mem_iff_left (Ideal.pow_le_self k.succ_ne_zero (s i))
    simp only [e]
    split_ifs with c
    · exact h k u z c s i
    · simp [mulVec_add]
theorem adic_complete_quotient {N : ℕ} (l : I ^ N ≤ J) : IsAdicComplete (I.map (Ideal.Quotient.mk J)) (A ⧸ J) :=
  nilpotent_ideal_is_adic_complete_adic_completion_fundamentals ⟨N, by rw [← Ideal.map_pow]; exact (Ideal.map_eq_bot_iff_le_ker _).2 (by rwa [Ideal.mk_ker])⟩
section
variable (e : frame_structure_pade_approximation_main p t)
include e
theorem frame_structure_pade_approximation_main.ring_hom_agreement_mod_J (project_onto_lie_g : (p : A) ∈ I) {N : ℕ} (l : I ^ N ≤ J) (a : ∀ f, x' f - x f ∈ I) (b : ∀ i, x' (t i) - x (t i) ∈ J) (f : R) :
    x' f - x f ∈ J :=
  have := adic_complete_quotient l
  Ideal.Quotient.eq.1 (DFunLike.congr_fun (e.ext (I := I.map (Ideal.Quotient.mk J)) (Ideal.mem_map_of_mem _ project_onto_lie_g)
    (x := (Ideal.Quotient.mk J).comp x) (x' := (Ideal.Quotient.mk J).comp x') (fun f => Ideal.mem_map_of_mem _ (a f))
    fun i => Ideal.Quotient.eq.2 (b i)) f)
theorem frame_structure_pade_approximation_main.indep_2 [Fact p.Prime] [IsDomain A] [CharP A p] (x : R →+* A) {Q : MvPolynomial (Fin m) ℤ}
    (q : Q.map (Int.castRingHom (ZMod p)) ≠ 0) : ¬ (p : R) ∣ MvPolynomial.aeval t Q := fun ⟨w, s⟩ => by
  have : CharP A⟦X⟧ p := CharP.of_ringHom_of_ne_zero C p (Fact.out (p := p.Prime)).ne_zero
  obtain ⟨N, c⟩ := nz (fun i => x (t i)) q
  obtain ⟨y, ⟨-, hy⟩, -⟩ := e A⟦X⟧ (.span {X}) inferInstance (by simp) (C.comp x) (fun i => C (x (t i)) + X ^ (N i + 1))
    fun i => by simp [Ideal.mem_span_singleton]
  have := congrArg y s
  rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, MvPolynomial.map_aeval] at this
  exact c (Eq.trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) (funext hy).symm rfl) this)
theorem frame_structure_pade_approximation_main.unit_avoidance_subset [IsLocalRing A] [IsHausdorff (Ideal.span {(p : A)}) A] {s : Finset R}
    (g : ∀ r, ∃ z ∈ Subring.closure (s : Set R), (p : R) ∣ r - z) (a : ∀ f, ¬ IsUnit (x' f - x f)) (b : ∀ i, x' (t i) = x (t i)) :
    x' = x := by
  obtain ⟨D, hD⟩ : ∃ D : Ideal A, D = .span ((fun f => x' f - x f) '' s) := ⟨_, rfl⟩
  have project_onto_lie_g := Ideal.mem_span_singleton_self (p : A)
  have c : ∀ f, x' f - x f ∈ Ideal.span {(p : A)} ⊔ D := fun f => by
    obtain ⟨z, integer_matrix_one, w, total_scale⟩ := g f
    rw [eq_add_of_sub_eq total_scale, map_add, map_add, add_sub_add_comm, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ project_onto_lie_g) (Ideal.Quotient.eq.1 (RingHom.eqOn_set_closure
      (f := (Ideal.Quotient.mk D).comp x') (g := (Ideal.Quotient.mk D).comp x)
      (fun r u => Ideal.Quotient.eq.2 (hD ▸ Ideal.subset_span ⟨r, u, rfl⟩)) integer_matrix_one))
  have d : D ≤ .span {(p : A)} := Submodule.le_of_le_smul_of_le_jacobson_bot (I := D)
    (hD ▸ Submodule.fg_span (s.finite_toSet.image _)) (hD.trans_le (Ideal.span_le.2 (Set.forall_mem_image.2 fun f _ =>
      IsLocalRing.maximalIdeal_le_jacobson _ (a f)))) (hD.trans_le (Ideal.span_le.2 (Set.forall_mem_image.2 fun f _ =>
      e.ring_hom_agreement_mod_J (Ideal.mem_sup_left project_onto_lie_g) (N := 2) (by
        rw [sq, Ideal.sup_mul, Ideal.mul_sup D]
        exact sup_le (le_sup_of_le_left Ideal.mul_le_left) (sup_le_sup Ideal.mul_le_right le_rfl)) c (by simp [b]) f)))
  exact RingHom.ext fun f => sub_eq_zero.1 (eq_zero_of_mem_all_powers (I := .span {(p : A)}) fun k =>
    e.ring_hom_agreement_mod_J project_onto_lie_g le_rfl (fun f => sup_le le_rfl d (c f)) (by simp [b]) f)
variable {d : Fin m → jacobian_criterion_structure R} (dt : ∀ i j, d i (t j) = if i = j then 1 else 0)
include dt
theorem frame_structure_pade_approximation_main.first (project_onto_lie_g : (p : A) ∈ I) {k : ℕ} (a : ∀ f, x' f - x f ∈ I) (b : ∀ i, x' (t i) - x (t i) ∈ I ^ k) (f : R) :
    x' f - x f - ∑ j, (x' (t j) - x (t j)) * x (d j f) ∈ I ^ (k + 1) := by
  have := adic_complete_quotient (le_refl (I ^ (k + 1)))
  refine Ideal.Quotient.eq.1 ((e.error_bound_for_injective_evaluation (I := I.map (Ideal.Quotient.mk (I ^ (k + 1)))) (Ideal.mem_map_of_mem _ project_onto_lie_g)
    (x := (Ideal.Quotient.mk _).comp x) (δ := .mk' (fun f => Ideal.Quotient.mk _ (x' f - x f)) fun f g => by
      rw [map_add, map_add, add_sub_add_comm, map_add]) (fun f g => Ideal.Quotient.eq.2 ?_) dt f).trans (by simp))
  convert Ideal.mul_mem_mul (e.ring_hom_agreement_mod_J project_onto_lie_g le_rfl a b f) (a g) using 1
  · rw [_root_.pow_succ]
  · simp only [map_mul]; ring
theorem frame_structure_pade_approximation_main.epsilon_ratio_multiplicative (u : IsUnit (of fun i j => d i (t' j)).det) : frame_structure_pade_approximation_main p t' := fun B _ I _ project_onto_lie_g x τ s => by
  have k := fun (v : Fin m → B) (c : ∀ i, v i ∈ I) => (e B I ‹_› project_onto_lie_g x (fun i => x (t i) + v i) (by simpa using c)).exists
  have : Nonempty (R →+* B) := ⟨x⟩
  choose! y one_le_y_x y2 using k
  obtain ⟨v, ⟨v1, v2⟩, v3⟩ := adic_hensel_unique_solution (I := I) (fun v j => y v (t' j) - τ j) (L := ((of fun i j => d i (t' j)).map x)ᵀ)
    (by rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact u.map x)
    (fun j => by simpa using sub_mem (one_le_y_x 0 (fun _ => zero_mem _) (t' j)) (s j)) fun k v z a b j => by
      have c : ∀ i, (v + z) i ∈ I := fun i => add_mem (a i) (Ideal.pow_le_self k.succ_ne_zero (b i))
      have o : ∀ i, y (v + z) (t i) - y v (t i) = z i := fun i => by simp [y2 _ a, y2 _ c]
      convert add_mem (e.first dt project_onto_lie_g (x := y v) (x' := y (v + z)) (fun f => by simpa using sub_mem (one_le_y_x _ c f) (one_le_y_x _ a f))
        (fun i => o i ▸ b i) (t' j)) (sum_mem fun i (_ : i ∈ Finset.univ) =>
          (_root_.pow_succ I (k + 1)).ge (Ideal.mul_mem_mul (b i) (one_le_y_x _ a (d i (t' j))))) using 1
      simp only [o, Pi.sub_apply, mulVec, dotProduct, transpose_apply, map_apply, of_apply, mul_comm (z _), sub_mul,
        Finset.sum_sub_distrib]
      ring
  refine ⟨y v, ⟨one_le_y_x v v1, fun j => sub_eq_zero.1 (congrFun v2 j)⟩, fun w ⟨w_of_EE_identity, w_of_WEx_identity⟩ => ?_⟩
  have c := fun i => w_of_EE_identity (t i)
  have o : y (fun i => w (t i) - x (t i)) = w :=
    e.ext project_onto_lie_g (fun f => by simpa using sub_mem (one_le_y_x _ c f) (w_of_EE_identity f)) fun i => by simp [y2 _ c]
  rw [← v3 _ ⟨c, funext fun j => by simp [o, w_of_WEx_identity]⟩, o]
end
theorem tale_quotient_properties [Fact p.Prime] [IsDomain (R ⧸ Ideal.span {(p : R)})] {f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}}
    (algebraic_extension_formally_etale : f.Etale) (amf_construction : ∀ i, f (.X i) = Ideal.Quotient.mk _ (t i)) : IsNoetherianRing (R ⧸ Ideal.span {(p : R)}) ∧
    IsIntegrallyClosed (R ⧸ Ideal.span {(p : R)}) ∧ (∃ s : Finset R, ∀ r, ∃ z ∈ Subring.closure (s : Set R), (p : R) ∣ r - z) ∧
    ∀ b, ¬ (p : R) ∣ b → ∃ Q : MvPolynomial (Fin m) ℤ, Q.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      MvPolynomial.aeval t Q ∈ Ideal.span {b, (p : R)} := by
  algebraize [f]
  obtain ⟨a1, a2⟩ := etale_implies_algebraic_and_integrally_closed (A := MvPolynomial (Fin m) (ZMod p)) (S := R ⧸ Ideal.span {(p : R)})
  refine ⟨Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin m) (ZMod p)) _, a2, ?_, fun b c => ?_⟩
  · obtain ⟨s, hs⟩ := (Algebra.FiniteType.trans (R := ℤ) (S := MvPolynomial (Fin m) (ZMod p)) (A := R ⧸ Ideal.span {(p : R)})
      inferInstance inferInstance).1
    obtain ⟨s', -, s1, s2⟩ := Set.exists_subset_image_finite_and (f := Ideal.Quotient.mk (Ideal.span {(p : R)})) (s := .univ)
      (p := fun u => Subring.closure u = ⊤) |>.1 ⟨s, fun z _ => by simpa using Ideal.Quotient.mk_surjective z, s.finite_toSet,
        eq_top_iff.2 fun z _ => Subring.closure_le.2 (Set.union_subset (by rintro _ ⟨z, rfl⟩; simp) Subring.subset_closure)
          (Algebra.mem_adjoin_iff.1 (hs.ge Algebra.mem_top))⟩
    refine ⟨s1.toFinset, fun r => ?_⟩
    obtain ⟨z, integer_matrix_one, total_scale⟩ := (RingHom.map_closure _ _).trans s2 |>.ge (Subring.mem_top (Ideal.Quotient.mk _ r))
    exact ⟨z, by simpa using integer_matrix_one, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 total_scale.symm)⟩
  obtain ⟨Q, q0, w, e⟩ := (a1.1 (Ideal.Quotient.mk _ b)).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 c))
  obtain ⟨Q, rfl⟩ := MvPolynomial.map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) Q
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨v, boolean_component_weight⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Eq.trans (DFunLike.congr_fun (MvPolynomial.ringHom_ext'
    (f := (Ideal.Quotient.mk _).comp (MvPolynomial.aeval (R := ℤ) t : MvPolynomial (Fin m) ℤ →+* R))
    (g := f.comp (MvPolynomial.map (Int.castRingHom (ZMod p)))) (Subsingleton.elim _ _) fun i => by simp [amf_construction]) Q) e))
  exact ⟨Q, q0, Ideal.mem_span_pair.2 ⟨w, v, (eq_add_of_sub_eq' boolean_component_weight).symm ▸ by ring⟩⟩
theorem lifting_ring_homomorphism (u : IsUnit (η h)) (sat : ∀ r, (p : S) ∣ η r → (p : R) ∣ r) (den : ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r)
    (g : R ⧸ Ideal.span {(p : R)} →+* A) (u' : IsUnit (g (Ideal.Quotient.mk _ h))) :
    ∃ κ : S →+* A, ∀ r, κ (η r) = g (Ideal.Quotient.mk _ r) :=
  let _ := (Ideal.quotientMap _ η (span_le_comap_span (p := p) η)).toAlgebra
  have := (quotient_map_injective_and_localization u sat den).2
  ⟨(IsLocalization.Away.lift _ u').comp (Ideal.Quotient.mk (.span {(p : S)})), fun r =>
    IsLocalization.Away.lift_eq (S := S ⧸ Ideal.span {(p : S)}) _ u' (Ideal.Quotient.mk _ r)⟩
theorem pp_characterization {k : ℕ} {a : A} : a ∈ Ideal.span {(p : A)} ^ k ↔ (p : A) ^ k ∣ a := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
section
variable (hp : p.Prime) [IsAdicComplete (Ideal.span {(p : R)}) R]
include hp
theorem regular_implies_property_adic_completion_fundamentals (o : p ≠ 2) (r : IsRegular (p : R)) : divisibility_data p R :=
  ⟨fun _ z => (exists_unit_factorization_p_pow hp (Ideal.mem_span_singleton_self (p : R)) z).elim fun w e => e ▸ (r.pow _).mul w.isRegular, hp.ne_zero,
    fun j => (prime_span_is_prime hp (Ideal.mem_span_singleton_self (p : R)) o).elim fun q s => ⟨_, (s j).1⟩⟩
theorem coeff_power_membership_adic_completion_fundamentals (o : p ≠ 2) (F : polynomial_function_family S) (π : F.π = p) {v : S} {j : ℕ} (s : η h * v ∈ matrix_compatibility_under_map p η (h * h) j) :
    ∀ k, F.divided_power_sequence k * v ^ k ∈ matrix_compatibility_under_map p η (h * h) j := fun k => by
  cases k with
  | zero => simp [polynomial_function_family.divided_power_sequence]
  | succ k =>
    obtain ⟨q, hq⟩ := prime_span_is_prime hp (Ideal.mem_span_singleton_self (p : R)) o
    obtain ⟨c, e⟩ := (hq k).2
    rw [polynomial_function_family.divided_power_sequence, π, F.eq_of_forall_mul_equiv (factorial_ne_zero _) ((F.hq k).trans (show _ = _ • η (q k) by
      rw [← map_nsmul, (hq k).1, map_pow, map_natCast, π])), e, map_mul, map_pow, map_natCast, ← mul_assoc, ← _root_.pow_succ',
      mul_right_comm]
    refine mul_mem (eta_power_mul_mem_implies_p_power_mul_mem ?_) (eta_r_in_approx_set c)
    rw [map_mul, ← sq (η h), ← pow_mul, ← pow_sub_mul_pow _ (show k + 1 ≤ 2 * ((k + 1) / 2 + 1) by omega), mul_assoc, ← mul_pow]
    exact mul_mem (pow_mem (eta_r_in_approx_set h) _) (pow_mem s _)
theorem matrix_entry_congruence (o : p ≠ 2) (P : Prime (p : R)) (F : polynomial_function_family S) (π : F.π = p) (l : ∀ k, ∀ z ∈ F.J k, (p : S) ^ k ∣ z) (c : differential_matrix_data R n m)
    (ψ : R →+* R) {v : Fin m → S} (boolean_component_weight : ∀ i, is_O_at_point p η (v i)) {G : Matrix n n S} (hG : ∀ i j, is_O_at_point p η (G i j)) (i j : n) :
    is_O_at_point p η ((c.Y F (c.transfer_relation_c F (η.comp ψ) v) (-v) * G) i j) := by
  obtain ⟨h, h1, h2⟩ := is_p_approximable_finite_product P (y := Sum.elim v fun a : n × n => G a.1 a.2) (Sum.forall.2 ⟨boolean_component_weight, fun _ => hG _ _⟩)
  refine ⟨h * h, fun d => (P.dvd_or_dvd d).elim h1 h1, fun k => ?_⟩
  have a := fun i => mem_approx_monotone_in_h (dvd_mul_right h h) (h2 i k)
  have b : ∀ z ∈ F.J k, z ∈ matrix_compatibility_under_map p η (h * h) k := fun z s => (l k z s).elim fun w e => e ▸ p_pow_j_mul_y_mem_approx
  rw [mul_apply, Finset.mul_sum]
  refine sum_mem fun r _ => ?_
  rw [mul_left_comm, map_mul, mul_assoc, c.Y_apply]
  exact mul_mem (formal_sum_in_subring F b (fun i => coeff_power_membership_adic_completion_fundamentals hp o F π (by simpa using neg_mem (a (.inl i)))) fun I =>
    formal_sum_in_subring F b (fun i => coeff_power_membership_adic_completion_fundamentals hp o F π (a (.inl i))) fun _ => eta_r_in_approx_set _) (mul_mem (eta_r_in_approx_set h) (a (.inr (r, j))))
variable (g : IsRegular (p : S)) (sat : ∀ r, (p : S) ∣ η r → (p : R) ∣ r)
include g sat
theorem hensel_lemma_style {k : ℕ} (z : k ≠ 0) {r : R} {Q : S} (e : η r = k • Q) : ∃ Q₀, r = k • Q₀ := by
  obtain ⟨w, s⟩ := exists_unit_factorization_p_pow hp (Ideal.mem_span_singleton_self (p : R)) z
  obtain ⟨c, rfl⟩ := dvd_lift_of_regular g sat (k.factorization p) r ⟨η w * Q, by
    rw [e, nsmul_eq_mul, ← map_natCast η k, s, map_mul, map_pow, map_natCast, mul_assoc]⟩
  exact ⟨w⁻¹.1 * c, by rw [nsmul_eq_mul, s, mul_assoc, w.mul_inv_cancel_left]⟩
omit hp in
theorem hausdorff_completeness_eta [IsHausdorff (Ideal.span {(p : S)}) S] {y : S} (a : ∀ k, ∃ r, (p : S) ^ k ∣ y - η r) : ∃ r, η r = y := by
  choose r hr using a
  obtain ⟨z, hz⟩ := IsPrecomplete.prec (I := .span {(p : R)}) inferInstance (f := r) fun {k l} s => SModEq.sub_mem.2 (by
    rw [smul_eq_mul, Ideal.mul_top, pp_characterization]
    exact dvd_lift_of_regular g sat _ _ (by simpa using dvd_sub ((pow_dvd_pow _ s).trans (hr l)) (hr k)))
  refine ⟨z, (sub_eq_zero.1 (eq_zero_of_mem_all_powers (I := .span {(p : S)}) fun k => pp_characterization.2 ?_)).symm⟩
  have := SModEq.sub_mem.1 (hz k)
  rw [smul_eq_mul, Ideal.mul_top, pp_characterization] at this
  simpa using dvd_add (hr k) (show (p : S) ^ k ∣ η (r k) - η z by simpa using map_dvd η this)
theorem pad_index_with_zeros [IsHausdorff (Ideal.span {(p : S)}) S] [IsDomain (R ⧸ Ideal.span {(p : R)})] (P : Prime (p : R))
    (H1 : ∀ x : FractionRing (R ⧸ Ideal.span {(p : R)}), (∀ (P : Ideal (R ⧸ Ideal.span {(p : R)})) [P.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime P) → ∃ t ∉ P, t • x ∈ (1 : Submodule (R ⧸ Ideal.span {(p : R)}) _)) →
      x ∈ (1 : Submodule (R ⧸ Ideal.span {(p : R)}) _))
    (al : ∀ b, ¬ (p : R) ∣ b → ∃ Q : MvPolynomial (Fin m) ℤ, Q.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      MvPolynomial.aeval t Q ∈ Ideal.span {b, (p : R)}) (h0 : ¬ (p : R) ∣ h) (u : IsUnit (η h))
    (den : ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r) {G : Matrix n n S} (gamma_bound_to_self_bound : ∀ i j, is_O_at_point p η (G i j))
    (H : ∀ N : Fin m → ℕ, ∃ (τ : R →+* R⟦X⟧) (τ' : S →+* S⟦X⟧), (∀ f, τ' (η f) = (τ f).map η) ∧ (∀ f, coeff 0 (τ' f) = f) ∧
      (∀ i, τ (t i) = C (t i) + X ^ (N i + 1)) ∧ ∀ E, 0 < E → ∀ j r s,
        ∃ w : n → n → R, p ^ (32 * E + j / E) * coeff j (τ' (G r s)) = ∑ a, ∑ b, η (w a b) * G a b) (r s : n) :
    ∃ z, η z = G r s := hausdorff_completeness_eta g sat fun k => by
  induction k with
  | zero => simp
  | succ k ih =>
  obtain ⟨r₀, y, e⟩ := ih
  have := Fact.mk hp
  have z : ∀ r, ¬ (p : R) ∣ r → Ideal.Quotient.mk (.span {(p : R)}) r ≠ 0 := fun r => mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1
  have : CharP (R ⧸ Ideal.span {(p : R)}) p := (CharP.charP_iff_prime_eq_zero hp).2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl)
  have i := IsFractionRing.injective (R ⧸ Ideal.span {(p : R)}) (FractionRing (R ⧸ Ideal.span {(p : R)}))
  obtain ⟨κ, ceil_t_pow⟩ := lifting_ring_homomorphism u sat den _ ((map_ne_zero_iff _ i).2 (z h h0)).isUnit
  obtain ⟨h', h1, h2⟩ := is_p_approximable_finite_product P (y := fun a : n × n => G a.1 a.2) fun _ => gamma_bound_to_self_bound _ _
  obtain ⟨l, a, ad_orthogonality⟩ := den y
  obtain ⟨Q, q, trace_of_triple_product⟩ := al _ (mt (P.dvd_of_dvd_pow (n := l)) h0)
  obtain ⟨c, hc⟩ := approximation_by_tau H1 _ κ ceil_t_pow (map_pow η h l ▸ ad_orthogonality) q trace_of_triple_product (z h' h1) fun N => by
    obtain ⟨τ, τ', t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := H N
    refine ⟨τ, τ', t1, t2 y, sum_bounded_by_next_growth, fun E mu_prime_at_base => ⟨32 * E + k + 2, fun j => ?_⟩⟩
    obtain ⟨w, hw⟩ := opaque_implication_3 E mu_prime_at_base j r s
    obtain ⟨a, b, o⟩ := mem_approx_implies_p_pow_differences (show η h' * ∑ a, ∑ b, η (w a b) * G a b ∈ matrix_compatibility_under_map p η h' (32 * E + j / E + k + 1) by
      simp only [Finset.mul_sum, mul_left_comm (η h')]
      exact sum_mem fun a _ => sum_mem fun b _ => mul_mem (eta_r_in_approx_set _) (h2 (a, b) _))
    rw [← hw, eq_add_of_sub_eq e, map_add, map_add, t1, coeff_map, map_mul, map_pow, map_natCast, ← map_natCast (C (R := S)),
      ← map_pow C, coeff_C_mul] at o
    rw [show 32 * E + k + 2 + j / E = 32 * E + j / E + k + 2 by ring]
    generalize 32 * E + j / E = d at o ⊢
    obtain ⟨a', ha⟩ := dvd_lift_of_regular g sat (d + k) (a - h' ^ (d + k + 2) * p ^ d * coeff j (τ r₀))
      ⟨η h' ^ (d + k + 2) * coeff j (τ' y) - p * b, by
        simp only [map_sub, map_mul, map_pow, map_natCast]; linear_combination -o⟩
    refine ⟨a', b, (g.pow (d + k)).1 ?_⟩
    have := congrArg η ha
    simp only [map_sub, map_mul, map_pow, map_natCast] at this ⊢
    linear_combination o + this
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨b, ad_orthogonality⟩ := ad_orthogonality
  obtain ⟨v, boolean_component_weight⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (i (a₁ := Ideal.Quotient.mk _ a)
    (a₂ := Ideal.Quotient.mk _ (h ^ l * c)) (by
      have := congrArg κ ad_orthogonality
      rw [map_sub, map_mul, map_mul, ← map_pow, ceil_t_pow, ceil_t_pow, ← hc, ← map_natCast η, ceil_t_pow, map_natCast, CharP.cast_eq_zero (R ⧸ _), map_zero,
        zero_mul, sub_eq_zero] at this
      rw [← this, map_mul, map_mul])))
  obtain ⟨w, hw⟩ : (p : S) ∣ y - η c := (u.pow l).dvd_mul_left.1 ⟨b + η v, by
    have := congrArg η boolean_component_weight
    simp only [map_sub, map_mul, map_pow, map_natCast] at this
    linear_combination ad_orthogonality + this⟩
  exact ⟨r₀ + p ^ k * c, w, by simp only [map_add, map_mul, map_pow, map_natCast]; linear_combination e + p ^ k * hw⟩
end

end almost_complex_lattice_automorphic.weight_decomposition_data
