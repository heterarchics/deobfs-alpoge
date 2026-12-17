import Proofs.mobius_height_dynamics

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.M
open Polynomial

section differential_operator_structure
variable {E : Type} [Field E]

def submodule_x (de : ℕ) (a : Fin (de + 1) → E) : MvPolynomial (Fin 2) E :=
  ∑ k : Fin (de + 1), MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (de - k)

theorem homogeneous_poly_is_homogeneous_diophantine_approximation_main_2 (de : ℕ) (a : Fin (de + 1) → E) : (submodule_x de a).IsHomogeneous de := by
  unfold submodule_x
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
  have hk := k.isLt
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (a k)).mul
    ((MvPolynomial.isHomogeneous_X E (0 : Fin 2)).pow (k : ℕ))).mul
    ((MvPolynomial.isHomogeneous_X E (1 : Fin 2)).pow (de - k))
  convert h using 1
  omega

theorem homogeneous_poly_aeval {A : Type} [CommRing A] [Algebra E A] (de : ℕ) (a : Fin (de + 1) → E)
    (v : Fin 2 → A) : MvPolynomial.aeval v (submodule_x de a) =
      ∑ k : Fin (de + 1), algebraMap E A (a k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [submodule_x, map_sum, mul_assoc]

theorem homogeneous_poly_eval (de : ℕ) (a : Fin (de + 1) → E) (v : Fin 2 → E) :
    MvPolynomial.eval v (submodule_x de a) = ∑ k : Fin (de + 1), a k * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [submodule_x, map_sum, mul_assoc]

theorem homogeneous_poly_map_ring_hom {E' : Type} [Field E'] (s : E →+* E') (de : ℕ) (a : Fin (de + 1) → E) :
    MvPolynomial.map s (submodule_x de a) = submodule_x de (fun k => s (a k)) := by
  simp [submodule_x, map_sum]

theorem vandermonde_smul_C (de : ℕ) (μ : E) (a : Fin (de + 1) → E) :
    submodule_x de (fun k => μ * a k) = MvPolynomial.C μ * submodule_x de a := by
  simp only [submodule_x, Finset.mul_sum, MvPolynomial.C_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem pair_coeff_vandermonde (m0 : compatible_valuation_family_structure.galois_analytic_division_framework) {K : Type} [Field K] [Infinite K] {de : ℕ} (g : coprime_homogeneous_pair K de) (i : Fin 2) :
    ![g.F, g.G] i = submodule_x de (fun k => coefficient_matrix_height_comparison_framework de ![g.F, g.G] (i, k)) := by
  obtain ⟨-, -, -, -, -, hact, -⟩ := m0 K de g
  apply MvPolynomial.funext
  intro v
  have e1 : MvPolynomial.eval v (![g.F, g.G] i) = g.base_tag_true v i := by fin_cases i <;> rfl
  rw [e1, hact v i, homogeneous_poly_eval]

def binomial_poly_def (de : ℕ) (a : Fin (de + 1) → E) : E[X] := ∑ k : Fin (de + 1), C (a k) * X ^ (k : ℕ)

theorem poly_from_coeffs_coeff_diophantine_approximation_main_2_2 (de : ℕ) (a : Fin (de + 1) → E) (k : Fin (de + 1)) : (binomial_poly_def de a).coeff k = a k := by
  simp [binomial_poly_def, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]

theorem poly_from_coeffs_natDegree_le (de : ℕ) (a : Fin (de + 1) → E) : (binomial_poly_def de a).natDegree ≤ de := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := k.isLt
  omega

theorem poly_eval_factorization (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    (binomial_poly_def de a).eval x = ∑ k : Fin (de + 1), a k * x ^ (k : ℕ) := by
  simp [binomial_poly_def, eval_finsetSum]

theorem monic_poly_decompose (de : ℕ) (p : E[X]) (hp : p.natDegree ≤ de) : p = binomial_poly_def de (fun k => p.coeff k) := by
  ext n
  simp only [binomial_poly_def, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hn : n ≤ de
  · rw [Finset.sum_eq_single ⟨n, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    have := b.isLt
    omega

def relation_system_structure (de : ℕ) (c : Fin 2 × Fin (de + 1) → E) (v y : Fin 2 → E) : Prop :=
  (∑ k : Fin (de + 1), c (0, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 1 =
    (∑ k : Fin (de + 1), c (1, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 0

theorem eval_at_one_zero (de : ℕ) (a : Fin (de + 1) → E) :
    ∑ k : Fin (de + 1), a k * ((1 : E) ^ (k : ℕ) * (0 : E) ^ (de - k)) = a (Fin.last de) := by
  rw [Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have : (b : ℕ) < de := Fin.val_lt_last hb
    rw [zero_pow (by omega), mul_zero, mul_zero]
  · simp

theorem eval_at_x_one (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    ∑ k : Fin (de + 1), a k * (x ^ (k : ℕ) * (1 : E) ^ (de - k)) = (binomial_poly_def de a).eval x := by
  simp [poly_eval_factorization]

theorem cross_mul_eq (α β γ δ : E) (w : Fin 2 → E) (hw : w ≠ 0) (h1 : α * w 1 = β * w 0)
    (h2 : γ * w 1 = δ * w 0) : α * δ = β * γ := by
  have e1 : w 1 * (α * δ - β * γ) = 0 := by linear_combination δ * h1 - β * h2
  have e0 : w 0 * (α * δ - β * γ) = 0 := by linear_combination γ * h1 - α * h2
  by_contra kernel_nonzero
  have hd : α * δ - β * γ ≠ 0 := sub_ne_zero.mpr kernel_nonzero
  apply hw
  funext i
  fin_cases i
  · simpa using (mul_eq_zero.mp e0).resolve_right hd
  · simpa using (mul_eq_zero.mp e1).resolve_right hd

theorem coprime_divisibility_factor (P Q p q : E[X]) (hcop : IsCoprime P Q) (hP : P ≠ 0) (hd : p.natDegree ≤ P.natDegree)
    (h : p * Q = q * P) : ∃ μ : E, p = C μ * P ∧ q = C μ * Q := by
  obtain ⟨r, hr⟩ : P ∣ p := hcop.dvd_of_dvd_mul_right ⟨q, by rw [h, mul_comm]⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, r = C μ := by
    by_cases hr' : r = 0
    · exact ⟨0, by simp [hr']⟩
    · refine ⟨r.coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
      have := natDegree_mul hP hr'
      rw [← hr] at this
      omega
  subst hr
  refine ⟨μ, mul_comm _ _, ?_⟩
  apply mul_right_cancel₀ hP
  rw [← h]
  ring

end differential_operator_structure

theorem option_proj_consistent {E : Type} [Field E] (w : Fin 2 → E) (z : Option E) (h : compatible_valuation_family_structure.slope_from_pair w = z) :
    w 0 * option_to_vector z 1 = w 1 * option_to_vector z 0 := by
  unfold compatible_valuation_family_structure.slope_from_pair at h
  split_ifs at h with h1
  · subst h
    simp [option_to_vector, h1]
  · subst h
    simp only [option_to_vector, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, mul_one]
    field_simp

theorem option_proj_map_ring_hom {A B : Type} [Field A] [Field B] (s : A →+* B) (x : Option A) :
    option_to_vector (x.map s) = fun i => s (option_to_vector x i) := by
  cases x <;> funext i <;> fin_cases i <;> simp [option_to_vector]

theorem option_proj_nonzero {A : Type} [Field A] (x : Option A) : option_to_vector x ≠ 0 := by
  cases x with
  | none => intro h; simpa [option_to_vector] using congrFun h 0
  | some a => intro h; simpa [option_to_vector] using congrFun h 1

theorem vandermonde_proportionality_uniqueness (m0 : compatible_valuation_family_structure.galois_analytic_division_framework) {K ι : Type} [Field K] {de : ℕ} (g : coprime_homogeneous_pair K de) (T : Finset ι)
    (p : ι → Option K) (hp : Function.Injective p) (x_var_high : ι → Fin 2 → K) (hy0 : ∀ x ∈ T, x_var_high x ≠ 0)
    (hT : 2 * de < T.card) (hg : ∀ x ∈ T, relation_system_structure de (coefficient_matrix_height_comparison_framework de ![g.F, g.G]) (option_to_vector (p x)) (x_var_high x))
    (c : Fin 2 × Fin (de + 1) → K) (hc : ∀ x ∈ T, relation_system_structure de c (option_to_vector (p x)) (x_var_high x)) :
    ∃ μ : K, c = μ • coefficient_matrix_height_comparison_framework de ![g.F, g.G] := by
  classical
  obtain ⟨h_divides, hq_exists, hcop, htop, h_deg, -⟩ := m0 K de g
  set color_branch_selection := coefficient_matrix_height_comparison_framework de ![g.F, g.G] with h_s_c_ne_zero
  set P := compatible_valuation_family_structure.regular_add_scalar g.F
  set Q := compatible_valuation_family_structure.regular_add_scalar g.G
  have hP : P = binomial_poly_def de (fun k => color_branch_selection (0, k)) := by
    rw [monic_poly_decompose de P h_divides]; congr 1; funext k; exact (h_deg k).1.symm
  have hQ : Q = binomial_poly_def de (fun k => color_branch_selection (1, k)) := by
    rw [monic_poly_decompose de Q hq_exists]; congr 1; funext k; exact (h_deg k).2.symm
  set pc := binomial_poly_def de (fun k => c (0, k))
  set qc := binomial_poly_def de (fun k => c (1, k))
  set R := pc * Q - qc * P with hR
  have h_sign_order_bounds : R.natDegree ≤ 2 * de := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 : pc.natDegree ≤ de := poly_from_coeffs_natDegree_le de _
      exact natDegree_mul_le.trans (by omega)
    · have h1 : qc.natDegree ≤ de := poly_from_coeffs_natDegree_le de _
      exact natDegree_mul_le.trans (by omega)
  set option_eval_logheight : Finset K := (T.image p).eraseNone
  have hroots : ∀ a ∈ option_eval_logheight, R.eval a = 0 := by
    intro a ha
    rw [Finset.mem_eraseNone, Finset.mem_image] at ha
    obtain ⟨x, hx, hpx⟩ := ha
    have h1 := hc x hx
    have h2 := hg x hx
    unfold relation_system_structure at h1 h2
    rw [hpx] at h1 h2
    simp only [option_to_vector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    rw [eval_at_x_one, eval_at_x_one] at h1 h2
    rw [← hP, ← hQ] at h2
    have := cross_mul_eq _ _ _ _ (x_var_high x) (hy0 x hx) h1 h2
    simp only [hR, eval_sub, eval_mul]
    rw [this]; ring
  have h_witness_19 : R = 0 := by
    by_cases hn : none ∈ T.image p
    · obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hn
      have h1 := hc x hx
      have h2 := hg x hx
      unfold relation_system_structure at h1 h2
      rw [hpx] at h1 h2
      simp only [option_to_vector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
      rw [eval_at_one_zero, eval_at_one_zero] at h1 h2
      have hx' := cross_mul_eq _ _ _ _ (x_var_high x) (hy0 x hx) h1 h2
      have coeff_even_zero : R.coeff (2 * de) = 0 := by
        rw [hR, coeff_sub, two_mul,
          coeff_mul_add_eq_of_natDegree_le (poly_from_coeffs_natDegree_le de _) (by rw [hQ]; exact poly_from_coeffs_natDegree_le de _),
          coeff_mul_add_eq_of_natDegree_le (poly_from_coeffs_natDegree_le de _) (by rw [hP]; exact poly_from_coeffs_natDegree_le de _)]
        have e0 := poly_from_coeffs_coeff_diophantine_approximation_main_2_2 de (fun k => c (0, k)) (Fin.last de)
        have e1 := poly_from_coeffs_coeff_diophantine_approximation_main_2_2 de (fun k => c (1, k)) (Fin.last de)
        have e2 := poly_from_coeffs_coeff_diophantine_approximation_main_2_2 de (fun k => color_branch_selection (0, k)) (Fin.last de)
        have eval_rename_sum_inr_eq_aeval_map := poly_from_coeffs_coeff_diophantine_approximation_main_2_2 de (fun k => color_branch_selection (1, k)) (Fin.last de)
        simp only [Fin.val_last] at e0 e1 e2 eval_rename_sum_inr_eq_aeval_map
        rw [hP, hQ, e0, e1, e2, eval_rename_sum_inr_eq_aeval_map, hx']
        ring
      have hcard : 2 * de ≤ option_eval_logheight.card := by
        rw [Finset.card_eraseNone_of_mem hn, Finset.card_image_of_injective _ hp]
        omega
      by_contra r_nonneg
      have kernel_nonzero : R.natDegree ≠ 2 * de := fun h =>
        r_nonneg (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h]; exact coeff_even_zero))
      exact r_nonneg (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R option_eval_logheight hroots (by omega))
    · have hcard : T.card = option_eval_logheight.card := by
        rw [Finset.card_eraseNone_of_not_mem hn, Finset.card_image_of_injective _ hp]
      exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R option_eval_logheight hroots (by omega)
  have heq : pc * Q = qc * P := sub_eq_zero.mp h_witness_19
  obtain ⟨μ, hμ0, hμ1⟩ : ∃ μ : K, pc = C μ * P ∧ qc = C μ * Q := by
    rcases htop with h | h
    · have h_find_spec_3 : P.natDegree = de := le_antisymm h_divides (le_natDegree_of_ne_zero h)
      have hP0 : P ≠ 0 := fun h' => h (by simp [h'])
      exact coprime_divisibility_factor P Q pc qc hcop hP0 (by rw [h_find_spec_3]; exact poly_from_coeffs_natDegree_le de _) heq
    · have h_intro_42 : Q.natDegree = de := le_antisymm hq_exists (le_natDegree_of_ne_zero h)
      have h_log_height_nonneg_2 : Q ≠ 0 := fun h' => h (by simp [h'])
      obtain ⟨μ, h1, h2⟩ := coprime_divisibility_factor Q P qc pc hcop.symm h_log_height_nonneg_2 (by rw [h_intro_42]; exact poly_from_coeffs_natDegree_le de _)
        heq.symm
      exact ⟨μ, h2, h1⟩
  refine ⟨μ, ?_⟩
  funext integrable_fderiv_smul
  obtain ⟨i, k⟩ := integrable_fderiv_smul
  fin_cases i
  · have := congrArg (fun p => p.coeff k) hμ0
    simp only [coeff_C_mul] at this
    rw [poly_from_coeffs_coeff_diophantine_approximation_main_2_2, hP, poly_from_coeffs_coeff_diophantine_approximation_main_2_2] at this
    simpa using this
  · have := congrArg (fun p => p.coeff k) hμ1
    simp only [coeff_C_mul] at this
    rw [poly_from_coeffs_coeff_diophantine_approximation_main_2_2, hQ, poly_from_coeffs_coeff_diophantine_approximation_main_2_2] at this
    simpa using this

theorem pair_descent_existence_from_def_properties (m0 : compatible_valuation_family_structure.galois_analytic_division_framework) : compatible_valuation_family_structure.pair_descent_existence := by
  intro K' K _ _ _ _ s de g T hT height_invariance_under_field_embedding
  letI : Algebra K' K := s.toAlgebra
  obtain ⟨-, -, -, htop, h_deg, hact, -, -, -⟩ := m0 K de g
  set color_branch_selection := coefficient_matrix_height_comparison_framework de ![g.F, g.G] with h_s_c_ne_zero
  have h_mapped_sub_exists : ∀ x : Option K', ∃ y : Option K', x ∈ T → compatible_valuation_family_structure.mapped_sub g (x.map s) = y.map s := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨y, hy⟩ := height_invariance_under_field_embedding x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨none, fun h => absurd h hx⟩
  choose y hy using h_mapped_sub_exists
  have h_equiv_inductive : ∀ x ∈ T, relation_system_structure de color_branch_selection (option_to_vector (x.map s)) (fun i => s (option_to_vector (y x) i)) := by
    intro x hx
    have h1 := option_proj_consistent (g.base_tag_true (option_to_vector (x.map s))) _ (hy x hx)
    rw [option_proj_map_ring_hom s (y x)] at h1
    unfold relation_system_structure
    rw [← hact (option_to_vector (x.map s)) 0, ← hact (option_to_vector (x.map s)) 1]
    exact h1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, color_branch_selection (i₀, Fin.last de) ≠ 0 := by
    rcases htop with h | h
    · exact ⟨0, by rw [(h_deg (Fin.last de)).1]; simpa [Fin.val_last] using h⟩
    · exact ⟨1, by rw [(h_deg (Fin.last de)).2]; simpa [Fin.val_last] using h⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K' K, φ (color_branch_selection (i₀, Fin.last de)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hi₀ ((Module.forall_dual_apply_eq_zero_iff K' _).mp h)
  have key : ∀ (a : K) (b : K'), φ (a * s b) = φ a * b := fun a b => by
    have e : a * s b = b • a := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [e, map_smul, smul_eq_mul, mul_comm]
  have graded_eigenvector_fixed : ∀ (i : Fin 2) (v : Fin 2 → K') (z : K'),
      φ ((∑ k : Fin (de + 1), color_branch_selection (i, k) * (s (v 0) ^ (k : ℕ) * s (v 1) ^ (de - k))) * s z) =
        (∑ k : Fin (de + 1), φ (color_branch_selection (i, k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * z := by
    intro i v z
    rw [Finset.sum_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_pow, ← map_mul, mul_assoc, ← map_mul, key]
    ring
  have h_sub_equiv : ∀ x ∈ T, relation_system_structure de (fun integrable_fderiv_smul => φ (color_branch_selection integrable_fderiv_smul)) (option_to_vector x) (option_to_vector (y x)) := by
    intro x hx
    have h := congrArg φ (h_equiv_inductive x hx)
    unfold relation_system_structure at h ⊢
    rw [option_proj_map_ring_hom] at h
    rw [graded_eigenvector_fixed, graded_eigenvector_fixed] at h
    exact h
  have orthogonal_bracket_yields_scalar : ∀ x ∈ T, relation_system_structure de (fun integrable_fderiv_smul => s (φ (color_branch_selection integrable_fderiv_smul))) (option_to_vector (x.map s))
      (fun i => s (option_to_vector (y x) i)) := by
    intro x hx
    have h := congrArg s (h_sub_equiv x hx)
    unfold relation_system_structure at h ⊢
    rw [option_proj_map_ring_hom]
    simpa only [map_mul, map_sum, map_pow] using h
  have hy0 : ∀ x ∈ T, (fun i => s (option_to_vector (y x) i)) ≠ 0 := by
    intro x _
    rw [← option_proj_map_ring_hom]
    exact option_proj_nonzero _
  obtain ⟨μ, h_mu_exists⟩ := vandermonde_proportionality_uniqueness m0 g T (fun x => x.map s) (Option.map_injective s.injective)
    (fun x i => s (option_to_vector (y x) i)) hy0 (by omega) h_equiv_inductive _ orthogonal_bracket_yields_scalar
  have hμ : μ ≠ 0 := by
    rintro rfl
    have h := congrFun h_mu_exists (i₀, Fin.last de)
    simp only [zero_smul, Pi.zero_apply] at h
    exact hφ ((map_eq_zero_iff s s.injective).mp h)
  have hcomp : ∀ i : Fin 2, (fun k => s (φ (color_branch_selection (i, k)))) = fun k => μ * color_branch_selection (i, k) := fun i =>
    funext fun k => by simpa using congrFun h_mu_exists (i, k)
  have hF : g.F = submodule_x de (fun k => color_branch_selection (0, k)) := pair_coeff_vandermonde m0 g 0
  have hG : g.G = submodule_x de (fun k => color_branch_selection (1, k)) := pair_coeff_vandermonde m0 g 1
  refine ⟨⟨submodule_x de (fun k => φ (color_branch_selection (0, k))), submodule_x de (fun k => φ (color_branch_selection (1, k))), homogeneous_poly_is_homogeneous_diophantine_approximation_main_2 _ _,
    homogeneous_poly_is_homogeneous_diophantine_approximation_main_2 _ _, ?_⟩, μ⁻¹, inv_ne_zero hμ, ?_, ?_⟩
  · intro v fatou_component
    by_contra hcon
    push Not at hcon
    let ψ : AlgebraicClosure K' →ₐ[K'] AlgebraicClosure K := IsAlgClosed.lift
    have complex_sign_to_zmod2 : ∀ i : Fin 2, ψ (MvPolynomial.aeval v (submodule_x de (fun k => φ (color_branch_selection (i, k))))) =
        algebraMap K (AlgebraicClosure K) μ *
          MvPolynomial.aeval (fun j => ψ (v j)) (submodule_x de (fun k => color_branch_selection (i, k))) := by
      intro i
      rw [homogeneous_poly_aeval, homogeneous_poly_aeval, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K' K (AlgebraicClosure K)]
      have h : s (φ (color_branch_selection (i, k))) = μ * color_branch_selection (i, k) := congrFun (hcomp i) k
      rw [show algebraMap K' K (φ (color_branch_selection (i, k))) = s (φ (color_branch_selection (i, k))) from rfl, h, map_mul]
      ring
    have hv' : (fun j => ψ (v j)) ≠ 0 := by
      intro h
      apply fatou_component
      funext j
      have := congrFun h j
      simpa using this
    have hμ' : algebraMap K (AlgebraicClosure K) μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ
    rcases g.lie_module_property _ hv' with h | h
    · apply h
      have := complex_sign_to_zmod2 0
      rw [hcon.1, map_zero] at this
      rw [hF]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
    · apply h
      have := complex_sign_to_zmod2 1
      rw [hcon.2, map_zero] at this
      rw [hG]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
  · show g.F = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (submodule_x de (fun k => φ (color_branch_selection (0, k))))
    rw [homogeneous_poly_map_ring_hom, hcomp 0, vandermonde_smul_C, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hF
  · show g.G = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (submodule_x de (fun k => φ (color_branch_selection (1, k))))
    rw [homogeneous_poly_map_ring_hom, hcomp 1, vandermonde_smul_C, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hG

end height_comparison_framework.M
