import Proofs.derivation_flatness
import Proofs.bounded_integrality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.flat_vanishing_divisibility
open Matrix almost_complex_lattice_automorphic.N almost_complex_lattice_automorphic.N.bounded_integrality matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Finsupp (degree single)

theorem det_height_bound_flat_vanishing_divisibility {A : Type} [CommRing A] {Φ : ℕ → A → Prop} {n e : ℕ} (one : Φ 0 1)
    (mul : ∀ {e e' f g}, Φ e f → Φ e' g → Φ (e + e' + 1) (f * g)) (neg : ∀ {e f}, Φ e f → Φ e (-f))
    (sum : ∀ {e} {f : Equiv.Perm (Fin n) → A}, (∀ σ, Φ e (f σ)) → Φ (e + 1) (∑ σ, f σ)) {M : Matrix (Fin n) (Fin n) A}
    (h : ∀ i j, Φ e (M i j)) : Φ ((e + 1) * n + 1) M.det := by
  have : ∀ (f : Fin n → Fin n) (s : Finset (Fin n)), Φ ((e + 1) * s.card) (∏ i ∈ s, M (f i) i) := fun f s => by
    induction s using Finset.induction_on with
    | empty => exact one
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (M _ _)]; exact mul ih (h _ _)
  rw [det_apply]
  refine sum fun σ => ?_
  have := this σ Finset.univ
  rw [Finset.card_fin] at this
  rcases Int.units_eq_one_or σ.sign with c | c <;> rw [c]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact neg this
variable {k : IntermediateField ℚ ℂ} {D E e e' m n : ℕ}
theorem perm_finset_card_le_D (h : n.factorial ≤ D) : (Finset.univ : Finset (Equiv.Perm (Fin n))).card ≤ D := by
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
theorem det_divisibility_bound_flat_vanishing_divisibility (hD : n.factorial ≤ D) {M : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, bounded_integral_element_bounded_integrality k (D ^ e) (M i j)) :
    bounded_integral_element_bounded_integrality k (D ^ ((e + 1) * n + 1)) M.det :=
  det_height_bound_flat_vanishing_divisibility (Φ := fun e => bounded_integral_element_bounded_integrality k (D ^ e)) (one_bounded_integral_bounded_integrality one_pos) (fun h h' => bounded_integral_element_bounded_integrality.le (pow_add D _ _ ▸ h.mul h')
    (n.factorial_pos.trans_le hD) (Nat.le_succ _)) bounded_integral_element_bounded_integrality.neg_2 (fun h => integrality_sum_finite (fun σ _ => h σ) (perm_finset_card_le_D hD)) h
theorem finite_set_uniform_divisibility {S : Set ℂ} (hS : S.Finite) (h : ∀ a ∈ S, vanishing_ideal_cone_geometry a) : ∃ (k : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ k) (D : ℕ),
    0 < D ∧ ∀ a ∈ S, bounded_integral_element_bounded_integrality k D a := by
  haveI := hS.to_subtype
  haveI fd := IntermediateField.finiteDimensional_adjoin fun a ha => (h a ha).isIntegral
  obtain ⟨D, h0, h1⟩ := finite_set_integrality_bound hS.toFinset fun a ha => IntermediateField.subset_adjoin ℚ S (hS.mem_toFinset.1 ha)
  exact ⟨_, fd, D, h0, fun a ha => h1 a (hS.mem_toFinset.2 ha)⟩

variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : derivation_eval_structure A N} {f g : A}
theorem is_linear_map (R : derivation_eval_structure A N) (w : List (Fin N)) : IsLinearMap ℂ (R.cons_vector w) := by
  induction w with
  | nil => exact R.ev.toLinearMap.isLinear
  | cons a w ih => exact ((ih.mk' _).comp (R.d a).toLinearMap).isLinear
theorem sum_distributes {J : Type} (w : List (Fin N)) (s : Finset J) (f : J → A) : R.cons_vector w (∑ j ∈ s, f j) = ∑ j ∈ s, R.cons_vector w (f j) :=
  map_sum ((is_linear_map R w).mk' _) f s
theorem product_coefficient_leibniz_mod_subring (w : List (Fin N)) : ∀ {f g : A}, (∀ u v, u.length + v.length = w.length → bounded_integral_element_bounded_integrality k E (R.cons_vector u f * R.cons_vector v g)) →
    bounded_integral_element_bounded_integrality k (E * 2 ^ w.length) (R.cons_vector w (f * g)) := by
  induction w with
  | nil => exact fun h => by simpa [derivation_eval_structure.cons_vector] using h [] [] rfl
  | cons a w ih =>
    intro f g h
    rw [derivation_eval_structure.cons_vector, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, (is_linear_map R w).map_add, List.length_cons, pow_succ, ← mul_assoc]
    exact (ih fun u v c => h u (a :: v) (congrArg (· + 1) c)).add
      (ih fun u v c => h (a :: u) v ((Nat.succ_add _ _).trans (congrArg (· + 1) c))) le_rfl
theorem flat_mul_right (h : R.Flat m f) (g : A) : R.Flat m (f * g) := fun w hw => by
  have := (product_coefficient_leibniz_mod_subring (R := R) (k := ⊤) (E := 0) (g := g) w fun u v c => by rw [h u (by omega), zero_mul]; exact zero_bounded_integral).2.2 (.refl ℂ)
  simpa using this
def p_adic_condition (k : IntermediateField ℚ ℂ) (R : derivation_eval_structure A N) (δ m D : ℕ) (f : A) : Prop :=
  ∀ w, w.length ≤ m → bounded_integral_element_bounded_integrality k (D * δ ^ (2 * w.length - 1)) (R.cons_vector w f)
variable {δ : ℕ}
theorem p_adic_condition.le (h : p_adic_condition k R δ m (D ^ e) f) (h0 : 0 < D) (h1 : 0 < δ) (he : e ≤ e') : p_adic_condition k R δ m (D ^ e') f :=
  fun w hw => (h w hw).up (mul_dvd_mul_right (pow_dvd_pow D he) _) (by positivity)
theorem p_adic_condition.mul (h : p_adic_condition k R δ m (D ^ e) f) (h' : p_adic_condition k R δ m (D ^ e') g) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) :
    p_adic_condition k R δ m (D ^ (e + e' + 1)) (f * g) := fun w hw =>
  (product_coefficient_leibniz_mod_subring (E := D ^ (e + e') * δ ^ (2 * w.length - 1)) w fun u v c => ((h u (by omega)).mul (h' v (by omega))).up (by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    exact mul_dvd_mul_left _ (pow_dvd_pow δ (by omega))) (by positivity)).up (by
    rw [pow_succ, mul_right_comm _ D]
    exact mul_dvd_mul_left _ ((pow_dvd_pow 2 hw).trans h2)) (by positivity)
theorem p_adic_condition.neg_2 (h : p_adic_condition k R δ m D f) : p_adic_condition k R δ m D (-f) := fun w hw => (is_linear_map R w).map_neg f ▸ (h w hw).neg_2
theorem p_adic_condition.add (h : p_adic_condition k R δ m D f) (h' : p_adic_condition k R δ m D g) (h2 : 2 ≤ E) : p_adic_condition k R δ m (D * E) (f + g) := fun w hw => by
  rw [(is_linear_map R w).map_add, mul_right_comm]
  exact (h w hw).add (h' w hw) h2
theorem wt_eq_sum_mul {J : Type} {s : Finset J} {f : J → A} (h : ∀ j ∈ s, p_adic_condition k R δ m D (f j)) (hs : s.card ≤ E) :
    p_adic_condition k R δ m (D * E) (∑ j ∈ s, f j) := fun w hw => by
  rw [sum_distributes, mul_right_comm]
  exact integrality_sum_finite (fun j hj => h j hj w hw) hs
theorem p_adic_condition.smul {c : ℂ} (h : p_adic_condition k R δ m D f) (hc : bounded_integral_element_bounded_integrality k E c) : p_adic_condition k R δ m (E * D) (c • f) := fun w hw => by
  rw [(is_linear_map R w).map_smul, mul_assoc]
  exact hc.mul (h w hw)
theorem divisibility_algebra_map {c : ℂ} (hc : bounded_integral_element_bounded_integrality k D c) : p_adic_condition k R δ m D (algebraMap ℂ A c) := fun
  | [], _ => by simpa [derivation_eval_structure.cons_vector] using hc
  | a :: w, _ => by rw [derivation_eval_structure.cons_vector, Derivation.map_algebraMap, (is_linear_map R w).map_zero]; exact zero_bounded_integral
theorem wt_one_eq_degree : p_adic_condition k R δ m (D ^ 0) 1 := by simpa using divisibility_algebra_map (R := R) (one_bounded_integral_bounded_integrality (k := k) one_pos)
theorem p_adic_condition.pow (h : p_adic_condition k R δ m (D ^ e) f) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (j : ℕ) :
    p_adic_condition k R δ m (D ^ ((e + 1) * j)) (f ^ j) := by
  induction j with
  | zero => exact pow_zero f ▸ wt_one_eq_degree
  | succ j ih => exact pow_succ f j ▸ ih.mul h h0 h1 h2
theorem mem_wt_iff_eigenvalue : p_adic_condition k R 1 m D f ↔ ∀ w, w.length ≤ m → bounded_integral_element_bounded_integrality k D (R.cons_vector w f) := by simp only [p_adic_condition, one_pow, mul_one]
theorem subring_closure_divisibility [FiniteDimensional ℚ k] {ι : Type} {G : ι → A} (h : f ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k)) :
    ∃ D₀ e, 0 < D₀ ∧ ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 2 ≤ D → 0 < δ → (∀ t, p_adic_condition k R δ m D (G t)) → p_adic_condition k R δ m (D ^ e) f := by
  induction h using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ | ⟨c, hc, rfl⟩ := hx
    · exact ⟨1, 1, one_pos, fun D _ _ _ _ _ _ h => (pow_one D).symm ▸ h t⟩
    · obtain ⟨D₀, h0, h1⟩ := finite_set_integrality_bound {c} fun a ha => Finset.mem_singleton.1 ha ▸ hc
      exact ⟨D₀, 1, h0, fun D _ _ h _ _ _ _ => divisibility_algebra_map ((h1 c (Finset.mem_singleton_self c)).up (h.trans (by simp)) (by positivity))⟩
  | zero => exact ⟨1, 0, one_pos, fun _ _ _ _ _ _ _ _ w _ => (is_linear_map R w).map_zero ▸ zero_bounded_integral⟩
  | one => exact ⟨1, 0, one_pos, fun _ _ _ _ _ _ _ _ => wt_one_eq_degree⟩
  | neg x _ ih => exact ih.imp fun _ ih => ih.imp fun _ ih => ⟨ih.1, fun D δ m a b c d h => (ih.2 D δ m a b c d h).neg_2⟩
  | add x y _ _ ih ih' =>
    obtain ⟨D₀, e, h0, h1⟩ := ih
    obtain ⟨D₁, e', h2, h3⟩ := ih'
    exact ⟨D₀ * D₁, e + e' + 1, by positivity, fun D δ m a b c d h => ((h1 D δ m (dvd_of_mul_right_dvd a) b c d h).le (by omega) d
      le_self_add).add ((h3 D δ m (dvd_of_mul_left_dvd a) b c d h).le (by omega) d le_add_self) c⟩
  | mul x y _ _ ih ih' =>
    obtain ⟨D₀, e, h0, h1⟩ := ih
    obtain ⟨D₁, e', h2, h3⟩ := ih'
    exact ⟨D₀ * D₁, e + e' + 1, by positivity, fun D δ m a b c d h => (h1 D δ m (dvd_of_mul_right_dvd a) b c d h).mul
      (h3 D δ m (dvd_of_mul_left_dvd a) b c d h) (by omega) d b⟩
theorem mvpolynomial_aeval_subring {ι : Type} {G : ι → A} {S : Subring A} {P : MvPolynomial ι ℂ} (h : ∀ c ∈ P.coeffs, algebraMap ℂ A c ∈ S)
    (h' : ∀ t, G t ∈ S) : MvPolynomial.aeval G P ∈ S := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun ν hν => mul_mem (h _ (MvPolynomial.coeff_mem_coeffs ν (MvPolynomial.mem_support_iff.1 hν)))
    (prod_mem fun t _ => pow_mem (h' t) _)
theorem product_eval (Λ : Fin N → ℂ) (w : List (Fin N)) : ∃ ν, degree ν = w.length ∧ (w.map Λ).prod = monomial_two_var Λ ν := by
  induction w with
  | nil => exact ⟨0, rfl, rfl⟩
  | cons a w ih => exact ih.elim fun ν h => ⟨ν + single a 1, by rw [degree_single_add, h.1]; rfl, by
      rw [monomial_product_single_add, ← h.2, List.map_cons, List.prod_cons, mul_comm]⟩
theorem divisibility_sum_product {J : Type} [Fintype J] {c x : J → ℂ} (hc : ∀ j, bounded_integral_element_bounded_integrality k (D ^ e) (c j)) (hx : ∀ j, bounded_integral_element_bounded_integrality k (E * D ^ e') (x j))
    (left_kernel_of_one_minus_eps : Fintype.card J ≤ D) : bounded_integral_element_bounded_integrality k (E * D ^ (e + e' + 1)) (∑ j, c j * x j) := by
  rw [pow_succ, pow_add, ← mul_assoc, mul_left_comm]
  exact integrality_sum_finite (fun j _ => (hc j).mul (hx j)) left_kernel_of_one_minus_eps
theorem matrix_inverse_solve {B : sq_matrix n ℂ} (h : B.det ≠ 0) {x y : Fin n → ℂ} (e : B *ᵥ x = y) (r : Fin n) : ∑ s, B⁻¹ r s * y s = x r := by
  show (B⁻¹ *ᵥ y) r = _
  rw [← e, mulVec_mulVec, nonsing_inv_mul _ h.isUnit, one_mulVec]

theorem main_transcendence_result_wrapper : derivative_evaluation_bound := by
  intro A _ _ N R ι _ n G b b' P Q l Λ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero
  have co : ∀ {P : MvPolynomial ι ℂ}, (∀ ν, vanishing_ideal_cone_geometry (P.coeff ν)) → ∀ c ∈ P.coeffs, vanishing_ideal_cone_geometry c := fun h c hc =>
    (MvPolynomial.mem_coeffs_iff.1 hc).elim fun ν e => e.2 ▸ h ν
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : ι → Fin n → ℂ, ∀ t r, R.ev (MvPolynomial.aeval G (Q t r)) = J t r := ⟨_, fun _ _ => rfl⟩
  have galois_sum_bound : ∀ t r, vanishing_ideal_cone_geometry (J t r) := fun t r => left_kernel_of_one_minus_eps t r ▸ mem_algebraicClosure_iff.1 (mvpolynomial_aeval_subring
    (S := (algebraicClosure ℚ ℂ).toSubring.comap R.ev.toRingHom) (fun c hc => mem_algebraicClosure_iff.2
      ((congrArg vanishing_ideal_cone_geometry (R.ev.commutes c)).mpr (co (fun ν => (h1 ν).2 t r) c hc))) fun t => mem_algebraicClosure_iff.2 (h4 t))
  obtain ⟨k, fd, D₀, s0, s1⟩ := finite_set_uniform_divisibility (S := (P.coeffs ∪ ⋃ t, ⋃ r, insert (J t r) (Q t r).coeffs) ∪ (insert l (Set.range Λ) ∪
    ((⋃ a, Set.range fun r => R.cons_vector [a] (G (b r))) ∪ Set.range fun t => R.ev (G t)))) (Set.toFinite _) (by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_iUnion, Set.forall_mem_insert, Set.forall_mem_range]
      exact ⟨⟨co fun ν => (h1 ν).1, galois_sum_bound, fun t r => co fun ν => (h1 ν).2 t r⟩, ⟨h2, fun a => (h3 a).1⟩, fun a => (h3 a).2, h4⟩)
  simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_iUnion, Set.forall_mem_insert, Set.forall_mem_range] at s1
  obtain ⟨⟨s1, s2, cancellation_mod_three⟩, ⟨existence_bound_nat_param, iterated_ack_right_bound⟩, e6_weight_finset, e7_weight_finset⟩ := s1
  obtain ⟨F, f1, f2⟩ : ∃ F : Option (ι × Fin n) → A, (∀ o, R.ev (F o) = 0 ∧
      F o ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k)) ∧ ∀ a t, R.d a (G t) = ∑ r, J t r • R.d a (G (b r)) +
        ∑ o : Option (Fin n), F (o.map (t, ·)) * R.d a (G (o.elim t b)) := by
    have c1 : ∀ c ∈ k, algebraMap ℂ A c ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k) := fun c h =>
      Subring.subset_closure (.inr ⟨c, h, rfl⟩)
    have c2 : ∀ t, G t ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k) := fun t => Subring.subset_closure (.inl ⟨t, rfl⟩)
    refine ⟨fun o => o.elim (1 - MvPolynomial.aeval G P) fun p => MvPolynomial.aeval G (Q p.1 p.2) - algebraMap ℂ A (J p.1 p.2),
      Option.rec ⟨by simp only [Option.elim, map_sub, map_one, h5, sub_self], sub_mem (one_mem _) (mvpolynomial_aeval_subring (fun c h => c1 c (s1 c h).1) c2)⟩
        fun p => ⟨(map_sub _ _ _).trans (sub_eq_zero.2 ((left_kernel_of_one_minus_eps _ _).trans (R.ev.commutes _).symm)),
          sub_mem (mvpolynomial_aeval_subring (fun c h => c1 c (cancellation_mod_three _ _ c h).1) c2) (c1 _ (s2 _ _).1)⟩, fun a t => ?_⟩
    simp only [Fintype.sum_option, Option.map, Option.elim, sub_mul, Finset.sum_sub_distrib, ← reduction_coordinate_height_dichotomy, Algebra.smul_def]
    ring
  choose d e d0 d1 using fun o => subring_closure_divisibility (R := R) (f1 o).2
  obtain ⟨e', he⟩ := Finite.exists_le e
  have d2 := Finset.prod_pos fun o (_ : o ∈ Finset.univ) => d0 o
  have d3 := fun o => Finset.dvd_prod_of_mem d (Finset.mem_univ o)
  generalize ∏ o, d o = D₁ at d2 d3
  obtain ⟨c, hc⟩ : rho_structure fun M => (D₀ * D₁ * (n + 2).factorial + M) * (((M + 2 + 1) * n + 1) * (4 * Module.finrank ℚ k + 1) *
    (M + 1) ^ N + 1) * (((M + 2 + 1) * n + e' + 9) * (2 * M) + 1) := by pb
  refine ⟨k, c, fd, fun M₀ => ?_⟩
  have m1 : M₀ ≤ M₀ + 2 ∧ 2 ≤ M₀ + 2 := by omega
  generalize M₀ + 2 = M at m1
  have n1 : ∀ D, D₀ ∣ D → 2 ≤ D → ∀ ν ∈ pair_set_bounded_dependence_structure N M, ∀ r s, bounded_integral_element_bounded_integrality k (D ^ (M + 2))
      (((l * monomial_two_var Λ ν) • (1 : sq_matrix n ℂ) - of fun r s => J (b' r) s) r s) := fun D a1 a2 ν hν r s => by
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.smul_apply, Matrix.one_apply]
    refine bounded_integral_element_bounded_integrality.add (D := D ^ (M + 1)) ?_ ((s2 _ _).neg_2.up (a1.trans (dvd_pow_self D M.succ_ne_zero)) (by positivity)) a2
    split_ifs
    · rw [smul_eq_mul, mul_one, mul_comm]
      exact ((divisibility_monomial_product (fun a => (iterated_ack_right_bound a).up a1 (by omega)) ν).le (by omega) (mem_pair_set_iff.1 hν)).mul (existence_bound_nat_param.up a1 (by omega))
    · rw [smul_zero]
      exact zero_bounded_integral
  have shift_two : ∀ D, D₀ * D₁ * (n + 2).factorial * 2 ^ M ∣ D → 0 < D →
      D₀ ∣ D ∧ D₁ ∣ D ∧ 2 ^ M ∣ D ∧ n + 2 ≤ D ∧ n.factorial ≤ D := fun D a1 a2 =>
    have a3 := dvd_of_mul_right_dvd a1
    have a_le_t_minus_invR_times_J_with_Q := Nat.le_of_dvd a2 (dvd_of_mul_left_dvd a3)
    ⟨dvd_of_mul_right_dvd (dvd_of_mul_right_dvd a3), dvd_of_mul_left_dvd (dvd_of_mul_right_dvd a3), dvd_of_mul_left_dvd a1,
      (Nat.self_le_factorial _).trans a_le_t_minus_invR_times_J_with_Q, (Nat.factorial_le le_self_add).trans a_le_t_minus_invR_times_J_with_Q⟩
  have degree_triple := shift_two _ dvd_rfl (by positivity)
  obtain ⟨D, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := integrality_inverse_finite_family (pair_set_bounded_dependence_structure N M) (by positivity) (fun ν hν => det_divisibility_bound_flat_vanishing_divisibility degree_triple.2.2.2.2
    (n1 _ degree_triple.1 (le_add_self.trans degree_triple.2.2.2.1) ν hν)) fintype_card_as_ncard
  obtain ⟨g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := shift_two D e1 e2
  have square_cubic_bound : ∀ ν ∈ pair_set_bounded_dependence_structure N M, ∀ r s, bounded_integral_element_bounded_integrality k (D ^ ((M + 2 + 1) * n + 1 + 1))
      (((l * monomial_two_var Λ ν) • (1 : sq_matrix n ℂ) - of fun r s => J (b' r) s)⁻¹ r s) := fun ν hν r s => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_comm (_⁻¹ : ℂ), adjugate_apply]
    refine (det_divisibility_bound_flat_vanishing_divisibility integer_null_vector_existence_result fun i j => ?_).mul (eventually_property_c_at_top ν hν)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [one_bounded_integral_bounded_integrality (by positivity), zero_bounded_integral, n1 D g1 (by omega) ν hν i j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D ^ ((M + 2 + 1) * n + e' + 9) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have main : ∀ m ≤ M, ∀ t, p_adic_condition k R δ m D (G t) := fun m => by
    induction m with
    | zero => exact fun _ t w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ (e7_weight_finset t).up (g1.mul_right _) (by positivity)
    | succ m ih =>
    intro hm t w hw
    replace ih := ih (by omega)
    obtain hw | hw := (Nat.le_succ_iff.1 hw)
    · exact ih t w hw
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain rfl : w.length = m := Nat.succ_injective hw
    have existence_bound_lie_auxiliary := (pow_dvd_pow 2 (Nat.le_of_succ_le hm)).trans eta2_over_eta3_cubed
    have one_le_y_x : ∀ t, bounded_integral_element_bounded_integrality k (δ ^ (2 * w.length) * D ^ (e' + 3)) (R.cons_vector (a :: w) (G t) - ∑ r, J t r * R.cons_vector (a :: w) (G (b r))) := fun t => by
      rw [derivation_eval_structure.cons_vector, f2, (is_linear_map R w).map_add, sum_distributes, sum_distributes]
      simp only [(is_linear_map R w).map_smul, smul_eq_mul, derivation_eval_structure.cons_vector]
      rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
      refine integrality_sum_finite (fun o _ => (product_coefficient_leibniz_mod_subring (E := δ ^ (2 * w.length) * D ^ (e' + 1)) w fun u v c => ?_).up
        (by rw [pow_succ D (e' + 1), ← mul_assoc]; exact mul_dvd_mul_left _ existence_bound_lie_auxiliary) (by positivity)) (by simp; omega)
      cases u with
      | nil => rw [derivation_eval_structure.cons_vector, (f1 _).1, zero_mul]; exact zero_bounded_integral
      | cons a' u =>
        rw [List.length_cons] at c
        refine (((d1 _ D δ _ ((d3 _).trans g2) existence_bound_lie_auxiliary (by omega) δ0 ih).le e2 δ0 (he _) (a' :: u) (by simp; omega)).mul
          (ih _ (a :: v) (by simp; omega))).up (dvd_of_eq ?_) (by positivity)
        rw [mul_mul_mul_comm, ← pow_add δ, mul_comm, List.length_cons, List.length_cons]
        exact congrArg (δ ^ · * _) (by omega)
    have y2 : ∀ r, bounded_integral_element_bounded_integrality k (δ ^ (2 * w.length) * D ^ ((M + 2 + 1) * n + 1 + 1 + (e' + 3) + 1)) (R.cons_vector (a :: w) (G (b r))) := fun r => by
      cases w with
      | nil => exact (e6_weight_finset a r).up ((g1.trans (dvd_pow_self D (Nat.succ_ne_zero _))).mul_left _) (by positivity)
      | cons a' w =>
        obtain ⟨ν, v1, v2⟩ := product_eval Λ (a :: a' :: w)
        have v3 := z_sub_x_ne_zero (a :: a' :: w) (by simp)
        simp only [left_kernel_of_one_minus_eps, v2] at v3
        refine (congrArg _ (matrix_inverse_solve v3 (x := fun r => R.cons_vector (a :: a' :: w) (G (b r))) ?_ r)).mp
          (divisibility_sum_product (square_cubic_bound ν (mem_pair_set_iff.2 (v1.trans_le hm)) r) (fun s => one_le_y_x (b' s)) (by simp; omega))
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        funext s
        rw [h7, v2]
        rfl
    rw [← sub_add_cancel (R.cons_vector (a :: w) (G t)) (∑ r, J t r * R.cons_vector (a :: w) (G (b r)))]
    refine (((one_le_y_x t).up (mul_dvd_mul_left _ (pow_dvd_pow D (by omega))) (by positivity)).add (divisibility_sum_product (e := 1) (fun r =>
      (s2 t r).up (g1.trans (by simp)) (by positivity)) y2 (by simp; omega)) (le_add_self.trans analytic_zeta_polynomial_dependence_result)).up ⟨D, ?_⟩ (by positivity)
    rw [show 2 * (a :: w).length - 1 = 2 * w.length + 1 from rfl, pow_succ δ]
    generalize δ ^ (2 * w.length) = z
    rw [hδ]
    ring
  refine integral_set_from_bound (D := δ ^ (2 * M) * D) (by positivity) ?_ fun z ⟨t, w, hw, e⟩ => e ▸ (main M le_rfl t w (hw.trans m1.1)).up
    (mul_comm D _ ▸ mul_dvd_mul_left D (pow_dvd_pow δ (by omega))) (by positivity)
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2))
  rw [hδ, ← pow_mul, ← pow_succ, pow_mul 2, pow_mul 2, pow_add 2]
  exact Nat.pow_le_pow_left (g_inverse_lipschitz.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)) _

theorem algebra_map_divisibility_preservation {ψ : A →ₐ[ℂ] A} {T : sq_matrix N ℂ} (h : R.Sub ψ T) (hT : ∀ a b, bounded_integral_element_bounded_integrality k (D ^ 1) (T a b)) (hD : N ≤ D) (w : List (Fin N)) :
    ∀ f, (∀ u, u.length = w.length → bounded_integral_element_bounded_integrality k E (R.cons_vector u f)) → bounded_integral_element_bounded_integrality k (E * D ^ (2 * w.length)) (R.cons_vector w (ψ f)) := by
  induction w with
  | nil => exact fun f hf => by simpa [derivation_eval_structure.cons_vector, (h f).1] using hf [] rfl
  | cons a w ih =>
    intro f hf
    simp only [derivation_eval_structure.cons_vector, (h f).2, sum_distributes, (is_linear_map R w).map_smul, smul_eq_mul]
    exact (show 1 + 2 * w.length + 1 = 2 * (a :: w).length by simp; omega) ▸ divisibility_sum_product (fun b => hT b a)
      (fun b => ih _ fun u c => hf (b :: u) (congrArg (· + 1) c)) ((Fintype.card_fin N).trans_le hD)
theorem determinant_divisibility {φ : Fin (N + 1) → A} (h : ∀ i, p_adic_condition k R 1 (m + 1) (D ^ e) (φ i)) (h1 : (N + 1).factorial ≤ D) (h2 : 2 ^ m ∣ D) :
    p_adic_condition k R 1 m (D ^ ((e + 1) * (N + 1) + 1)) (R.ideal_map_preservation φ).det :=
  det_height_bound_flat_vanishing_divisibility (Φ := fun e => p_adic_condition k R 1 m (D ^ e)) wt_one_eq_degree (fun h h' => h.mul h' ((Nat.factorial_pos _).trans_le h1) one_pos h2) p_adic_condition.neg_2
    (fun h => wt_eq_sum_mul (fun σ _ => h σ) (perm_finset_card_le_D h1)) fun i => Fin.cases (fun w hw => h i w (hw.trans m.le_succ)) fun p =>
      mem_wt_iff_eigenvalue.2 fun w hw => mem_wt_iff_eigenvalue.1 (h i) (p :: w) (Nat.succ_le_succ hw)
theorem substitution_measure_bound_wrapper : self_referential_le_bound_2 := fun k N j => by
  obtain ⟨c, hc⟩ : rho_structure fun X => (2 * X + X + (N + 1).factorial) * (1 + (((((1 + 1) * N + 1) * j + (1 + 2 * X) + 1) * (N + 1) + 1) +
    ((1 + 1) * (N + 1) + 1 + 1) * (j - 1) + 1)) := by pb
  refine ⟨c, fun A _ _ R κ ι φ ψ T z M H h1 h2 => ?_⟩
  have m1 : M + 1 ≤ M + H + 2 ∧ H ≤ M + H + 2 ∧ 2 ≤ M + H + 2 := by omega
  generalize M + H + 2 = X at m1
  obtain ⟨D, d1, d2, d3, D4_vec_mul_injective⟩ : ∃ D, (N + 1).factorial ≤ D ∧ 2 ^ M ∣ D ∧ D ≤ 2 ^ (2 * X + X + (N + 1).factorial) ∧
      ∀ a ∈ R.derivation_orbit_set φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}, bounded_integral_element_bounded_integrality k (D ^ 1) a := by
    obtain ⟨D, a1, a2, a3⟩ := integrality_bound_existence h2
    refine ⟨D * 2 ^ M * (N + 1).factorial, Nat.le_mul_of_pos_left _ (by positivity), (dvd_mul_left _ _).mul_right _, ?_,
      fun a ha => (a3 a ha).up ⟨_, by rw [pow_one, mul_assoc]⟩ (by positivity)⟩
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (Nat.pow_le_pow_right two_pos (by omega))) Nat.lt_two_pow_self.le
  have d0 := (Nat.factorial_pos _).trans_le d1
  have w_of_EE_identity : ∀ i, p_adic_condition k R 1 (M + 1) (D ^ 1) (φ i) := fun i => mem_wt_iff_eigenvalue.2 fun w hw => D4_vec_mul_injective _ (.inl ⟨i, w, hw, rfl⟩)
  have w_of_WEx_identity : ∀ g a b, bounded_integral_element_bounded_integrality k (D ^ 1) (T g a b) := fun g a b => D4_vec_mul_injective _ (.inr (.inr ⟨g, a, b, rfl⟩))
  have W_cubed_zero : ∀ g i, p_adic_condition k R 1 (M + 1) (D ^ (((1 + 1) * N + 1) * j + (1 + 2 * X))) ((T g).det ^ j • ψ g (φ i)) := fun g i => by
    rw [pow_add, pow_mul]
    exact (mem_wt_iff_eigenvalue.2 fun w hw => bounded_integral_element_bounded_integrality.le (pow_add D _ _ ▸ algebra_map_divisibility_preservation (h1 g) (w_of_WEx_identity g) (N.le_succ.trans ((Nat.self_le_factorial _).trans d1)) w _
      fun u c => mem_wt_iff_eigenvalue.1 (w_of_EE_identity i) u (c.trans_le hw)) d0 (by omega)).smul ((det_divisibility_bound_flat_vanishing_divisibility ((Nat.factorial_le N.le_succ).trans d1) (w_of_WEx_identity g)).pow j)
  refine integral_set_from_bound (pow_pos d0 _) ((Nat.pow_le_pow_left d3 _).trans ((pow_mul _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos (hc X m1.2.2)))) ?_
  rintro _ (⟨i, w, hw, rfl⟩ | ⟨p, w, hw, rfl⟩)
  · exact (mem_wt_iff_eigenvalue.1 (w_of_EE_identity i) w (hw.trans M.le_succ)).le d0 le_self_add
  · rw [pow_add]
    refine mem_wt_iff_eigenvalue.1 (((determinant_divisibility (fun i => ?_) d1 d2).mul ((determinant_divisibility (fun i => w_of_EE_identity _) d1 d2).pow d0 one_pos d2 _) d0 one_pos d2).smul
      (D4_vec_mul_injective z (.inr (.inl rfl)))) w hw
    rw [Function.update_apply]
    split_ifs
    exacts [W_cubed_zero _ _, (w_of_EE_identity _).le d0 one_pos (by omega)]

end almost_complex_lattice_automorphic.transcendence_flatness_framework.flat_vanishing_divisibility
