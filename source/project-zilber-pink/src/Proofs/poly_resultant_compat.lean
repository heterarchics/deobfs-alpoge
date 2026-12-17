import Proofs.etale_formally_unramified

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Matrix Polynomial IsLocalRing
variable {R B A A' : Type} [CommRing R] [CommRing B] [CommRing A] [CommRing A'] {p r : ℕ} {V : ValuationSubring ℂ}

def filter_add_step : (Fin r → A) →ₗ[A] A[X] := Fintype.linearCombination A fun l => X ^ l.1
theorem poly_from_coeffs_expand (a : Fin r → A) : filter_add_step a = ∑ l, C (a l) * X ^ l.1 := by simp [filter_add_step, Fintype.linearCombination_apply, smul_eq_C_mul]
theorem poly_from_coeffs_coeff_adic_completion_fundamentals (a : Fin r → A) (l : Fin r) : (filter_add_step a).coeff l = a l := by simp [poly_from_coeffs_expand, coeff_X_pow, Fin.val_inj]
theorem poly_from_coeffs_map (f : A →+* A') (a : Fin r → A) : (filter_add_step a).map f = filter_add_step (f ∘ a) := by simp [poly_from_coeffs_expand, Polynomial.map_sum]
abbrev double_poly_map (f : A →+* A') : A[X][X] →+* A'[X][X] := mapRingHom (mapRingHom f)
theorem eval_map_eq_ev (f : A →+* A') (D : A[X][X]) (a : Fin r → A) : (double_poly_map f D).eval (filter_add_step (f ∘ a)) = (D.eval (filter_add_step a)).map f :=
  poly_from_coeffs_map f a ▸ (eval_map _ _).trans (eval₂_at_apply (mapRingHom f) _)
theorem double_poly_derivative_compat (f : A →+* A') (D : A[X][X]) (a : Fin r → A) :
    (double_poly_map f D).derivative.eval (filter_add_step (f ∘ a)) = (D.derivative.eval (filter_add_step a)).map f := (congrArg _ (derivative_map _ _)).trans (eval_map_eq_ev f _ a)
def lifting_condition_integrality_embedding_bounded (r : ℕ) (Q : A[X]) (μ : ℕ) : Matrix (Fin r) (Fin r) A := of fun j l => (Q * X ^ l.1).coeff (μ + j)
theorem resultant_matrix_det_commutes_with_ring_hom (f : A →+* A') (Q : A[X]) (μ : ℕ) : f (lifting_condition_integrality_embedding_bounded r Q μ).det = (lifting_condition_integrality_embedding_bounded r (Q.map f) μ).det :=
  (f.map_det _).trans (congrArg det (Matrix.ext fun j l => by simp [lifting_condition_integrality_embedding_bounded, ← coeff_map]))
theorem resultant_matrix_det_nonzero [IsDomain A] {Q : A[X]} (q : Q ≠ 0) : (lifting_condition_integrality_embedding_bounded r Q Q.natDegree).det ≠ 0 := by
  rw [det_of_upperTriangular (M := lifting_condition_integrality_embedding_bounded r Q Q.natDegree) fun j l (c : l < j) => coeff_eq_zero_of_natDegree_lt (by rw [natDegree_mul_X_pow _ q]; omega)]
  exact Finset.prod_ne_zero_iff.2 fun j _ => by simpa [lifting_condition_integrality_embedding_bounded] using q
theorem modular_form_norm_estimates (D : A[X][X]) {I J : Ideal A} (l : J ≤ I) {u₀ u z : Fin r → A} (a : ∀ i, (u - u₀) i ∈ I) (b : ∀ i, z i ∈ J) (μ : ℕ)
    (j : Fin r) : (D.eval (filter_add_step (u + z))).coeff (μ + j) - (D.eval (filter_add_step u)).coeff (μ + j) -
      (lifting_condition_integrality_embedding_bounded r (D.derivative.eval (filter_add_step u₀)) μ *ᵥ z) j ∈ J * I := by
  have m : ∀ (I : Ideal A) (a : Fin r → A), (∀ i, a i ∈ I) → filter_add_step a ∈ I.map C := fun I a t =>
    poly_from_coeffs_expand a ▸ sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (t i))
  obtain ⟨k, e⟩ := D.binomExpansion (filter_add_step u) (filter_add_step z)
  obtain ⟨k', e'⟩ := D.derivative.evalSubFactor (filter_add_step u) (filter_add_step u₀)
  rw [show (lifting_condition_integrality_embedding_bounded r (D.derivative.eval (filter_add_step u₀)) μ *ᵥ z) j = (D.derivative.eval (filter_add_step u₀) * filter_add_step z).coeff (μ + j) by
    simp [lifting_condition_integrality_embedding_bounded, mulVec, dotProduct, poly_from_coeffs_expand z, Finset.mul_sum, mul_left_comm _ (C _), mul_comm (z _)], ← coeff_sub, ← coeff_sub,
    map_add filter_add_step, show D.eval (filter_add_step u + filter_add_step z) - D.eval (filter_add_step u) - D.derivative.eval (filter_add_step u₀) * filter_add_step z =
      filter_add_step z * (k' * filter_add_step (u - u₀) + k * filter_add_step z) by rw [map_sub]; linear_combination e + filter_add_step z * e']
  exact Ideal.mem_map_C_iff.1 (Ideal.map_mul C J I ▸ Ideal.mul_mem_mul (m _ _ b) (add_mem (Ideal.mul_mem_left _ _ (m _ _ a))
    (Ideal.mul_mem_left _ _ (m _ _ fun i => l (b i))))) _
variable (i : Fin r)
def data_bundle_almost_complex_lattice_automorphic (φ : R →+* A) (u : A[X]) : MvPolynomial (Option (Fin r)) R →+* A[X][X] := MvPolynomial.eval₂Hom (C.comp (C.comp φ))
  fun q => q.elim X fun l => C ((if l = i then u else 0) - X ^ l.1)
theorem resultant_eval_hom_naturality (f : A →+* A') (φ : R →+* A) (u : A[X]) (Δ) : double_poly_map f (data_bundle_almost_complex_lattice_automorphic i φ u Δ) = data_bundle_almost_complex_lattice_automorphic i (f.comp φ) (u.map f) Δ :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (double_poly_map f).comp (data_bundle_almost_complex_lattice_automorphic i φ u)) (by simp [data_bundle_almost_complex_lattice_automorphic]) fun q => by
    cases q <;> simp [data_bundle_almost_complex_lattice_automorphic, apply_ite (Polynomial.map f), -map_sub]) Δ
theorem resultant_eval_hom_product_formula {K : Type} [Fintype K] {x : R →+* A} {Δ c} {a : K → Option (Fin r) → A} (u : A[X])
    (h : MvPolynomial.map x Δ = ∏ k, .C c * ∑ q, .C (a k q) * .X q) :
    data_bundle_almost_complex_lattice_automorphic i x u Δ = ∏ k, C (C c) * (C (C (a k none)) * X + C (C (a k i) * u - filter_add_step fun l => a k (some l))) := by
  rw [show data_bundle_almost_complex_lattice_automorphic i x u Δ = data_bundle_almost_complex_lattice_automorphic i (.id A) u (Δ.map x) from
    (MvPolynomial.eval₂_map x _ (C.comp (C.comp (.id A))) Δ).symm, h]
  simp [data_bundle_almost_complex_lattice_automorphic, poly_from_coeffs_expand, mul_sub, apply_ite C]
variable (ι : R →+* B) (g : Fin r → B) (F₀ : Fin r → R)
def quotient_Galois_by_subgroup (x' : B →+* V) : Prop := x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
variable {i ι g F₀}
theorem scaled_y0 {K : Type} [Fintype K] {z : K → B →+* V} {x : R →+* V} {c : V} (c0 : c ≠ 0) (integer_matrix_one : Function.Injective z)
    (total_scale : ∀ x' : B →+* V, x'.comp ι = x ↔ ∃ k, z k = x') {Δ : B → MvPolynomial (Option (Fin r)) R} (power_p_minus_one_in_closure : ∀ β,
      MvPolynomial.map x (Δ β) = ∏ k, .C c * ∑ q : Option (Fin r), .C (z k (q.elim (g i * β) g)) * .X q)
    (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) (u : ∃! x' : B →+* V, x'.comp ι = x ∧ quotient_Galois_by_subgroup i ι g F₀ x') :
    ∃ (x' : B →+* V) (F : Fin r → V) (P : V[X][X]) (γ : V), x'.comp ι = x ∧ quotient_Galois_by_subgroup i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * F j) ∧
      residue V ∘ F = residue V ∘ x ∘ F₀ ∧ γ ≠ 0 ∧ (P.eval (filter_add_step F)).map (residue V) ≠ 0 ∧
      data_bundle_almost_complex_lattice_automorphic i x 0 (Δ 1) = C (C γ) * ((X - C (filter_add_step F)) * P) ∧ ∀ β, (data_bundle_almost_complex_lattice_automorphic i x (filter_add_step F) (Δ β)).coeff 1 = C (γ * x' β) * P.eval (filter_add_step F) := by
  classical
  obtain ⟨x', ⟨a1, a2⟩, a3⟩ := u
  obtain ⟨k₀, rfl⟩ := (total_scale _).1 a1
  choose F f1 f2 using a2.2
  have l_fixes_vector_c : ∀ j, residue V (F j) = residue V (x (F₀ j)) := fun j => a1 ▸ Ideal.Quotient.eq.2 (f2 j)
  have : ∀ k, ∃ (γ : V) (a : Fin r → V), γ ≠ 0 ∧ (∀ l, z k (g l) = γ * a l) ∧
      (k ≠ k₀ → (C (a i) * filter_add_step F - filter_add_step a).map (residue V) ≠ 0) := fun k => by
    have : Nonempty (Fin r) := ⟨i⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun l => V.valuation (z k (g l))
    choose a ha using fun l => (V.valuation_le_iff _ _).1 (hj l)
    replace ha : ∀ l, z k (g l) = z k (g j) * a l := fun l => Subtype.ext ((ha l).symm.trans (mul_comm _ _))
    have ring_int_embedding : z k (g j) ≠ 0 := fun e => (n (z k)).elim fun l t => t (by rw [ha, e, zero_mul])
    refine ⟨_, a, ring_int_embedding, ha, fun t e => t (integer_matrix_one (a3 _ ⟨(total_scale _).2 ⟨k, rfl⟩, ?_⟩))⟩
    replace e : ∀ l, residue V (a i) * residue V (F l) = residue V (a l) := fun l => by
      simpa [poly_from_coeffs_coeff_adic_completion_fundamentals, sub_eq_zero] using congrArg (coeff · l) e
    obtain ⟨w, hw⟩ := (residue_ne_zero_iff_isUnit (a i)).1 (left_ne_zero_of_mul_eq_one ((e j).trans (by
      rw [← mul_left_cancel₀ ring_int_embedding ((mul_one _).trans (ha j)), map_one])))
    refine ⟨ha i ▸ mul_ne_zero ring_int_embedding (hw ▸ w.ne_zero), fun l => ⟨w⁻¹.1 * a l, by
      rw [ha i, ← hw, mul_assoc, w.mul_inv_cancel_left, ← ha], (residue_eq_zero_iff _).1 ?_⟩⟩
    rw [map_sub, map_mul, ← e, ← hw, ← mul_assoc, ← map_mul, w.inv_mul, map_one, one_mul, l_fixes_vector_c, ← (total_scale _).2 ⟨k, rfl⟩]
    exact sub_self _
  choose γ a bound_iterated k_leq_R_bound card_le_two_pow_T using this
  have p1 : ∀ k, (filter_add_step fun l => z k (g l)) = C (γ k) * filter_add_step (a k) := fun k => by
    rw [← smul_eq_C_mul, ← map_smul]; exact congrArg filter_add_step (funext (k_leq_R_bound k))
  have p2 : (filter_add_step fun l => z k₀ (g l)) = C (z k₀ (g i)) * filter_add_step F := by rw [← smul_eq_C_mul, ← map_smul]; exact congrArg filter_add_step (funext f1)
  refine ⟨_, F, ∏ k ∈ Finset.univ.erase k₀, (C (C (a k i)) * X - C (filter_add_step (a k))), c * z k₀ (g i) * ∏ k ∈ Finset.univ.erase k₀, c * γ k,
    a1, a2, f1, funext l_fixes_vector_c, mul_ne_zero (mul_ne_zero c0 a2.1) (Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero c0 (bound_iterated k)), ?_, ?_,
    fun β => ?_⟩
  · rw [eval_prod, Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k t => by simpa only [eval_sub, eval_mul, eval_C, eval_X] using card_le_two_pow_T k (Finset.ne_of_mem_erase t)
  · rw [resultant_eval_hom_product_formula i 0 (power_p_minus_one_in_closure 1), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), map_mul, map_mul, map_prod, map_prod,
      mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp only [Option.elim, mul_one, mul_zero, zero_sub]
    exact congrArg₂ _ (by rw [p2]; simp only [map_mul, map_neg]; ring) (Finset.prod_congr rfl fun k _ => by
      rw [p1, k_leq_R_bound]; simp only [map_mul, map_neg]; ring)
  · rw [resultant_eval_hom_product_formula i _ (power_p_minus_one_in_closure β), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    simp only [Option.elim]
    rw [p2, sub_self, map_zero, add_zero, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_zero_eq_eval_zero,
      eval_prod, eval_prod, mul_right_comm _ _ (z k₀ β), map_mul C, map_prod, mul_assoc (C _), ← Finset.prod_mul_distrib,
      ← mul_assoc, ← map_mul, map_mul (z k₀), ← mul_assoc]
    exact congrArg _ (Finset.prod_congr rfl fun k _ => by
      simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, p1, k_leq_R_bound k i, map_mul]; ring)
theorem relation_B_unique [IsLocalRing A] (D : A[X][X]) {u F F' : Fin r → A} {μ : ℕ} (d : IsUnit (lifting_condition_integrality_embedding_bounded r (D.derivative.eval (filter_add_step u)) μ).det)
    (a : residue A ∘ F = residue A ∘ u) (a' : residue A ∘ F' = residue A ∘ u) (b : D.eval (filter_add_step F) = 0)
    (b' : ∀ j : Fin r, (D.eval (filter_add_step F')).coeff (μ + j) = 0) : F' = F := by
  have l : Ideal.span (Set.range (F' - F)) ≤ maximalIdeal A :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.1 (congrFun (a'.trans a.symm) j))
  have e := modular_form_norm_estimates D l (fun j => Ideal.Quotient.eq.1 (congrFun a j)) (fun j => Ideal.subset_span ⟨j, rfl⟩) μ
  simp only [add_sub_cancel, b, b', coeff_zero, sub_self, zero_sub, neg_mem_iff, mul_comm _ (maximalIdeal A)] at e
  refine sub_eq_zero.1 (funext fun j => (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (Submodule.fg_span
    (Set.finite_range (F' - F))) (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (maximalIdeal_le_jacobson _)).le
      (Ideal.subset_span ⟨j, rfl⟩))
  rw [show (F' - F) j = ((lifting_condition_integrality_embedding_bounded r (D.derivative.eval (filter_add_step u)) μ)⁻¹ *ᵥ lifting_condition_integrality_embedding_bounded r (D.derivative.eval (filter_add_step u)) μ *ᵥ (F' - F)) j by
    rw [mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec], mulVec, dotProduct]
  exact sum_mem fun k _ => Ideal.mul_mem_left _ _ (e k)
theorem inst_mem_setOf {Y : (A →+* V) → Prop} (complex_coeq_id : ¬ IsUnit (p : V)) (p0 : (p : V) ≠ 0) (d : ∀ f, ¬ (p : A) ∣ f → ∃ y, Y y ∧ IsUnit (y f))
    (a : ℕ) (f : A) (h : ∀ y, Y y → (p : V) ^ a ∣ y f) : (p : A) ^ a ∣ f := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    obtain ⟨f, rfl⟩ : (p : A) ∣ f := by_contra fun c => (d f c).elim fun y t =>
      complex_coeq_id (isUnit_of_dvd_unit ((dvd_pow_self _ a.succ_ne_zero).trans (h y t.1)) t.2)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih f fun y t => (mul_dvd_mul_iff_left p0).1 (by simpa only [pow_succ', map_mul, map_natCast] using h y t))
theorem fderiv_norm_bound {𝒳 : Set (R →+* V)} (hp : p.Prime) (t_is_divisible_by_p : IsRegular (p : R)) [IsHausdorff (Ideal.span {(p : R)}) R] (P : Prime (p : R))
    (complex_coeq_id : ¬ IsUnit (p : V)) (proper_subgroup_existence : ι.Finite) (etale_and_subring : (Localization.awayMap ι p).Etale) (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0)
    (d : ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) (u : ∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ quotient_Galois_by_subgroup i ι g F₀ x') :
    ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S), IsRegular (p : S) ∧ IsAdicComplete (Ideal.span {(p : S)}) S →
    IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → quotient_Galois_by_subgroup i ι g F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F) := by
  have := bounded_root_growth_condition P t_is_divisible_by_p
  have p0 : (p : V) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have nd : ∀ {a b : R}, ¬ (p : R) ∣ a → ¬ (p : R) ∣ b → ¬ (p : R) ∣ a * b := fun a b c => (P.dvd_or_dvd c).elim a b
  obtain ⟨h₀, h0, h_delta_5, hΔ⟩ := finite_type_discriminant_factorization (κ := Option (Fin r)) (V := V) ι hp.ne_zero proper_subgroup_existence etale_and_subring
  obtain ⟨k, h₁, rfl, h1⟩ := (discrete_valuation_ring_factorization (π := (p : R))).2 h₀ h0
  obtain ⟨Δ, h_deficiency_eq⟩ : ∃ Δ : B → _, ∀ β, Δ β = h_delta_5 fun q => q.elim (g i * β) g := ⟨_, fun _ => rfl⟩
  have PT := fun (x : R →+* V) m (t : IsUnit (x h₁)) => have c : x (p ^ k * h₁) ≠ 0 := by simp [p0, t.ne_zero]
    (hΔ x c).elim fun _ a => a.elim fun _ a => a.elim fun z a => scaled_y0 c a.1 a.2.1 (Δ := Δ) (fun β => h_deficiency_eq β ▸ a.2.2 _) n (u x m)
  have squared_base_times_linear_param : ∀ x : R →+* V, double_poly_map x (data_bundle_almost_complex_lattice_automorphic i (.id R) 0 (Δ 1)) = data_bundle_almost_complex_lattice_automorphic i x 0 (Δ 1) := fun x => by rw [resultant_eval_hom_naturality, Polynomial.map_zero]; rfl
  obtain ⟨a, D, e, d0⟩ : ∃ a D, data_bundle_almost_complex_lattice_automorphic i (.id R) 0 (Δ 1) = C (C (p : R)) ^ a * D ∧ ¬ C (C (p : R)) ∣ D :=
    ⟨_, (FiniteMultiplicity.not_iff_forall.not_right.2 fun c => by
      obtain ⟨x, m, t⟩ := d h₁ h1
      obtain ⟨-, F, W, γ, -, -, -, -, g_at_base, w_is_grade_zero, e, -⟩ := PT x m t
      simp only [← map_pow, C_dvd_iff_dvd_coeff] at c
      rw [← squared_base_times_linear_param, show data_bundle_almost_complex_lattice_automorphic i (.id R) 0 (Δ 1) = 0 from ext fun a => ext fun b => discrete_valuation_ring_factorization.1 _ fun k => c k a b, map_zero] at e
      exact mul_ne_zero (by simpa) (mul_ne_zero (X_sub_C_ne_zero _) fun o => w_is_grade_zero (by simp [o])) e.symm).exists_eq_pow_mul_and_not_dvd⟩
  simp only [C_dvd_iff_dvd_coeff, not_forall] at d0
  obtain ⟨a1, a2, d0⟩ := d0
  have PT : ∀ x ∈ 𝒳, IsUnit (x h₁) → ∃ (x' : B →+* V) (F : Fin r → V), x'.comp ι = x ∧ quotient_Galois_by_subgroup i ι g F₀ x' ∧
      (∀ j, x' (g j) = x' (g i) * F j) ∧ residue V ∘ F = residue V ∘ x ∘ F₀ ∧ (double_poly_map x D).eval (filter_add_step F) = 0 ∧
      (IsUnit (x ((D.coeff a1).coeff a2)) → ((double_poly_map x D).derivative.eval (filter_add_step F)).map (residue V) ≠ 0) ∧
      ∀ β, (data_bundle_almost_complex_lattice_automorphic i x (filter_add_step F) (Δ β)).coeff 1 = C (p ^ a * x' β) * (double_poly_map x D).derivative.eval (filter_add_step F) := fun x m t => by
    obtain ⟨x', F, W, γ, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, g_at_base, w_is_grade_zero, o, le_two_pow_T⟩ := PT x m t
    rw [← squared_base_times_linear_param, e, map_mul, show double_poly_map x (C (C (p : R)) ^ a) = C (C ((p : V) ^ a)) by simp] at o
    have one_le_I_one := congrArg (fun E => E.derivative.eval (filter_add_step F)) o
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, zero_mul, zero_add, sub_zero, one_mul, eval_mul,
      eval_add, eval_C, eval_sub, eval_X, sub_self, add_zero] at one_le_I_one
    refine ⟨x', F, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, (mul_eq_zero_iff_left (C_ne_zero.2 (pow_ne_zero a p0))).1 (by
      simpa only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, mul_zero] using congrArg (eval (filter_add_step F)) o),
      fun c z => w_is_grade_zero ?_, fun β => by rw [le_two_pow_T, map_mul, map_mul, mul_right_comm, ← one_le_I_one, mul_right_comm]⟩
    obtain ⟨w, hw⟩ : γ ∣ p ^ a := c.dvd_mul_right.1 ⟨_, by
      simpa only [coeff_C_mul, coe_mapRingHom, coeff_map] using congrArg (fun E => (E.coeff a1).coeff a2) o⟩
    rw [hw, map_mul, mul_assoc] at one_le_I_one
    rw [← mul_left_cancel₀ (C_ne_zero.2 g_at_base) one_le_I_one, Polynomial.map_mul, z, mul_zero]
  have := (Ideal.span_singleton_prime P.1).2 P
  have q0 : (D.derivative.eval (filter_add_step F₀)).map (Ideal.Quotient.mk (.span {(p : R)})) ≠ 0 := fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 d0)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, -, o, -⟩ := PT x m t.1
    refine o t.2 (ext fun j => ?_)
    obtain ⟨w, hw⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 ((coeff_map _ j).symm.trans (congrArg (coeff · j) c))
    rw [← double_poly_derivative_compat, b, double_poly_derivative_compat, double_poly_derivative_compat, coeff_map, coeff_map, hw, map_mul, map_mul, map_natCast x, (residue_eq_zero_iff _).2 complex_coeq_id,
      zero_mul, coeff_zero]
  have mu_prime_at_base : ∀ j, (p : R) ∣ (D.eval (filter_add_step F₀)).coeff j := fun j => by_contra fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 c)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, o, -⟩ := PT x m t.1
    refine (residue_ne_zero_iff_isUnit _).2 t.2 ?_
    rw [← coeff_map, ← coeff_map, ← eval_map_eq_ev, ← eval_map_eq_ev, ← b, eval_map_eq_ev, o]; simp
  have q_bracket_bound := resultant_matrix_det_nonzero (r := r) q0
  rw [← leadingCoeff_ne_zero, leadingCoeff, coeff_map] at q0
  rw [← resultant_matrix_det_commutes_with_ring_hom] at q_bracket_bound
  generalize natDegree (R := R ⧸ Ideal.span {(p : R)}) _ = μ at q0 q_bracket_bound
  refine ⟨_, nd h1 (nd (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 q_bracket_bound) (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 q0)),
    fun S _ η ⟨real_span_lie, _⟩ t combine_tori => ?_⟩
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff, resultant_matrix_det_commutes_with_ring_hom, ← coeff_map, ← double_poly_derivative_compat] at t
  obtain ⟨w, ⟨w_of_EE_identity, w_of_WEx_identity⟩, -⟩ := adic_hensel_unique_solution (I := .span {(p : S)}) (fun w j => ((double_poly_map η D).eval (filter_add_step (η ∘ F₀ + w))).coeff (μ + j.1)) t.2.1
    (fun j => by rw [add_zero, eval_map_eq_ev, coeff_map]; exact span_le_comap_span η (Ideal.mem_span_singleton.2 (mu_prime_at_base _))) fun k v z b c j => by
      simpa only [add_assoc, ← pow_succ] using! modular_form_norm_estimates (double_poly_map η D) (Ideal.pow_le_self k.succ_ne_zero) (u := η ∘ F₀ + v)
        (fun j => by simpa using b j) c μ j
  replace w_of_EE_identity : ∀ j, (η ∘ F₀ + w) j - η (F₀ j) ∈ Ideal.span {(p : S)} := by simpa using w_of_EE_identity
  generalize η ∘ F₀ + w = F at w_of_EE_identity w_of_WEx_identity
  obtain ⟨v, boolean_component_weight⟩ : IsUnit (((double_poly_map η D).derivative.eval (filter_add_step F)).coeff μ) := by
    simpa using isUnit_add_mem_ideal t.2.2 (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk (.span {(p : S)})
      (((double_poly_map η D).derivative.eval (filter_add_step F)).coeff μ) = Ideal.Quotient.mk _ (((double_poly_map η D).derivative.eval (filter_add_step (η ∘ F₀))).coeff μ) by
        rw [← coeff_map, ← coeff_map, ← double_poly_derivative_compat, ← double_poly_derivative_compat]; congr 3
        exact congrArg filter_add_step (_root_.funext fun j => Ideal.Quotient.eq.2 (w_of_EE_identity j))))
  have : ∀ y : S →+* V, y.comp η ∈ 𝒳 → ∃ x' : B →+* V, x'.comp ι = y.comp η ∧ quotient_Galois_by_subgroup i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * y (F j)) ∧
      ∀ β, y (((data_bundle_almost_complex_lattice_automorphic i η (filter_add_step F) (Δ β)).coeff 1).coeff μ) = p ^ a * (x' β * y v) := fun y m => by
    obtain ⟨x', F', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, -, poly_struct_invariance⟩ := PT _ m (t.1.map y)
    have c : double_poly_map (y.comp η) D = double_poly_map y (double_poly_map η D) := by simp [Polynomial.map_map, mapRingHom_comp]
    rw [c] at le_two_pow_T poly_struct_invariance
    obtain rfl : y ∘ F = F' := relation_B_unique _ (u := y ∘ η ∘ F₀) (μ := μ) (by rw [double_poly_derivative_compat, ← resultant_matrix_det_commutes_with_ring_hom]; exact t.2.1.map y) block_matrix_assembly
      (funext fun j => Ideal.Quotient.eq.2 ((Ideal.span_singleton_le_iff_mem _).2 complex_coeq_id (map_sub y _ _ ▸ span_le_comap_span y (w_of_EE_identity j)))) le_two_pow_T
      fun j => by rw [eval_map_eq_ev, coeff_map, congrFun w_of_WEx_identity j]; exact map_zero y
    refine ⟨x', bound_iterated, k_leq_R_bound, card_le_two_pow_T, fun β => ?_⟩
    have := poly_struct_invariance β
    rw [double_poly_derivative_compat, ← poly_from_coeffs_map, ← resultant_eval_hom_naturality, coe_mapRingHom (mapRingHom y), coeff_map, coe_mapRingHom y] at this
    rw [← coeff_map, this, coeff_C_mul, coeff_map, boolean_component_weight, mul_assoc]
  choose x' c1 c2 abs_le_one_cases main_result_step_three using this
  choose c hc using fun β => inst_mem_setOf complex_coeq_id p0 combine_tori a _ fun y m => ⟨_, main_result_step_three y m β⟩
  have Y_sum_component : ∀ y m β, y (v⁻¹.1 * c β) = x' y m β := fun y m β => by
    have := main_result_step_three y m β
    rw [hc, map_mul, map_pow, map_natCast] at this
    rw [map_mul, mul_left_cancel₀ (pow_ne_zero a p0) this, mul_left_comm, ← map_mul, v.inv_mul, map_one, mul_one]
  have ex : ∀ {f f' : S}, (∀ y : S →+* V, y.comp η ∈ 𝒳 → y f = y f') → f = f' := fun o => sub_eq_zero.1 (discrete_valuation_ring_factorization.1 _ fun k =>
    inst_mem_setOf complex_coeq_id p0 combine_tori k _ fun y m => by rw [map_sub, o y m, sub_self]; exact dvd_zero _)
  obtain ⟨s, hs⟩ : ∃ s : B →+* S, ∀ β, s β = v⁻¹.1 * c β := ⟨
    { toFun β := v⁻¹.1 * c β
      map_one' := ex fun y m => by rw [Y_sum_component y m, map_one, map_one]
      map_mul' _ _ := ex fun y m => by rw [Y_sum_component y m, map_mul (x' y m), map_mul y, Y_sum_component y m, Y_sum_component y m]
      map_zero' := ex fun y m => by rw [Y_sum_component y m, map_zero, map_zero]
      map_add' _ _ := ex fun y m => by rw [Y_sum_component y m, map_add (x' y m), map_add y, Y_sum_component y m, Y_sum_component y m] }, fun _ => rfl⟩
  simp only [← hs] at Y_sum_component
  have T : ∀ β, (p : S) ^ a * v.1 * s β ∈ η.range ⊔ Subring.closure (Set.range F) := fun β => by
    rw [hs, mul_assoc, v.mul_inv_cancel_left, ← hc]
    have := resultant_eval_hom_naturality i (Subring.subtype _) (η.codRestrict (η.range ⊔ Subring.closure (Set.range F)) fun z =>
      le_sup_left (a := η.range) ⟨z, rfl⟩) (filter_add_step fun j => ⟨F j, le_sup_right (a := η.range) (Subring.subset_closure ⟨j, rfl⟩)⟩) (Δ β)
    rw [poly_from_coeffs_map] at this
    rw [show data_bundle_almost_complex_lattice_automorphic i η (filter_add_step F) (Δ β) = _ from this.symm, coe_mapRingHom, coeff_map, coe_mapRingHom, coeff_map]
    exact Subtype.prop _
  exact ⟨s, F, RingHom.ext fun z => ex fun y m => (Y_sum_component y m _).trans (DFunLike.congr_fun (c1 y m) z), fun j => ⟨ex fun y m => by
    rw [map_mul, Y_sum_component y m, Y_sum_component y m, abs_le_one_cases], Ideal.mem_span_singleton.1 (w_of_EE_identity j)⟩, fun y m => (RingHom.ext (Y_sum_component y m) : y.comp s = _) ▸ c2 y m,
    _, by simpa using T 1, (real_span_lie.pow a).mul v.isRegular, T⟩

end almost_complex_lattice_automorphic.weight_decomposition_data
