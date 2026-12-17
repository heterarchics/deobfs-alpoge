import Proofs.dual_basis_trace_embedding
import Proofs.zilber_density_galois
import Proofs.quadratic_form_transform_deriv
import Proofs.galois_height_bounds
import Proofs.matrix_quadratic_form_height

section

open multivariate_polynomial_homogeneous.algebraic_height_bounds_2 multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Height Module

variable {g k N c c' : ℕ} {L κ : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype κ]
    {δ ω : κ → L} {i : L →+* ℂ}
  {X : abelian_scheme_data g k ⊤} (D : X.hermitian_form_structure_matrix_quadratic_forms_3 N i) {a a' : phase_space_pair (Fin g)}
    {p y : pair_of_fin_functions (Fin g) N → L}

private theorem product_of_isolated_functions {α : Type} {Ω : Matrix (Fin g) (Fin g) ℂ}
    {Λ : AddSubgroup (rational_pair_type (Fin g))} {q : ℕ}
    {F : α → phase_space_pair (Fin g) → ℂ} (h : ∀ s, is_modular_form_condition Ω Λ q (F s)) (t : Finset α) :
    is_modular_form_condition Ω Λ (t.card * q) fun a => ∏ s ∈ t, F s a := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ => 1, differentiable_const _, fun a => by
      simp [complex_exponential_factor]⟩, fun l _ => funext fun a => by simp [gauss_kernel_twist, complex_exponential_factor]⟩
  | insert s t hs ih =>
    simp only [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, add_mul, one_mul,
      add_comm (_ * q)]
    exact (h s).mul ih

open Classical in
private noncomputable def cast_succ_2 {β : Type} (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} →
    β) (b : β) (s : L ≃ₐ[ℚ] L) : β :=
  if h : s = 1 then b else J ⟨s, h⟩

omit [IsGalois ℚ L] in
open Classical in
private theorem product_split_identity_matrix_quadratic_forms_3 {β : Type} (F : (L ≃ₐ[ℚ] L) → β → ℂ) (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} →
    β) (b : β) :
    ∏ s, F s (cast_succ_2 J b s) = F 1 b * ∏ s, F s.1 (J s) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ 1, cast_succ_2, dite_eq_left rfl]
  exact congrArg _ (Finset.prod_congr rfl fun s _ => by rw [cast_succ_2, dite_eq_right s.2])

namespace abelian_scheme_data.hermitian_form_structure_matrix_quadratic_forms_3

theorem product_function_bound (u : L ≃ₐ[ℚ] L) (J : (L ≃ₐ[ℚ] L) → pair_of_fin_functions (Fin g) N) :
    is_modular_form_condition X.Ω X.lattice (finrank ℚ L * N ^ 2) fun a => ∏ s, D.form (u * s) (J s) a := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  exact product_of_isolated_functions (fun s => D.scaled_kernel_condition (u * s) (J s)) _

omit [Fintype κ] in
theorem trace_is_isolated (δ : κ → L) (v) :
    is_modular_form_condition X.Ω X.lattice (finrank ℚ L * N ^ 2) (D.trace δ v) := by
  have := (analytic_submodule X.Ω X.lattice (finrank ℚ L * N ^ 2)).sum_mem (t := Finset.univ) fun u _ =>
    (analytic_submodule _ _ _).smul_mem (i (u (δ v.1))) (D.product_function_bound u v.2)
  convert this using 1
  refine Iff.of_eq (congrArg _ (funext fun a => ?_))
  simp [trace]

omit [Fintype κ] in
theorem trace_proportional_to_form (δ : κ → L) (hp : ∀ s : L ≃ₐ[ℚ] L, lifts_to_algebra_hom i (s ∘ p) fun b =>
    D.form s b a) :
    lifts_to_algebra_hom (algebraMap ℚ ℂ) (trace_product_def δ p) (D.trace δ · a) := by
  choose e e₀ he using hp
  refine ⟨∏ s, e s, Finset.prod_ne_zero_iff.2 fun s _ => e₀ s, funext fun v => ?_⟩
  have h : algebraMap ℚ ℂ (trace_product_def δ p v) = i (algebraMap ℚ L (trace_product_def δ p v)) := by simp
  rw [Pi.smul_apply, Function.comp_apply, h, trace_product_def, trace_eq_sum_automorphisms, map_sum,
    smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [fun s b => congrFun (he s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Finset.prod_mul_distrib,
    map_mul, map_prod, AlgEquiv.mul_apply]
  rw [← Equiv.prod_comp (Equiv.mulLeft u) e]
  exact mul_left_comm _ _ _

private noncomputable def trace_matrix_entry_trace_form_isolation_3 (a : phase_space_pair (Fin g)) (u : L ≃ₐ[ℚ] L) :
    Matrix ((L ≃ₐ[ℚ] L) → pair_of_fin_functions (Fin g) N) (Option (Fin g)) ℂ :=
  derivative_matrix (fun J x => ∏ s, D.form (u * s) (J s) x) a

omit [Fintype κ] in
private theorem trace_matrix_expansion_trace_form_isolation (δ : κ → L) (a : phase_space_pair (Fin g)) : derivative_matrix (D.trace δ) a =
    Matrix.of fun v j => ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * D.trace_matrix_entry_trace_form_isolation_3 a u v.2 j := by
  ext v j
  exact linear_combination_transform_distributes (φ := fun u (v : κ × ((L ≃ₐ[ℚ] L) → pair_of_fin_functions (Fin g) N)) x => ∏ s,
    D.form (u * s) (v.2 s) x)
    (fun u v => (D.product_function_bound u v.2).1) (fun u v => i (u (δ v.1))) a v j

omit [IsGalois ℚ L] in
open Classical in
private theorem determinant_nonvanishing_trace_form_isolation (N₀ : N ≠ 0) (a : phase_space_pair (Fin g)) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ J I,
    submatrix_determinant_matrix_quadratic_forms_2 (D.trace_matrix_entry_trace_form_isolation_3 a 1) (fun t => cast_succ_2 J (I t)) =
      (∏ s, D.form s.1 (J s) a) ^ (g + 1) * (e * matrix_extension N X.Ω ((N : ℝ) • a) I) := by
  obtain ⟨e, e₀, he⟩ := scaled_transform_proportional X.symmetric_implies N₀ a
  refine ⟨e, e₀, fun J I => ?_⟩
  have h := congrFun (transform_product_scaling (fun b => (D.scaled_kernel_condition 1 b).1)
    (product_of_isolated_functions (fun s => D.scaled_kernel_condition s.1 (J s)) Finset.univ).1 a) I
  rw [show D.form 1 = fun b x => evaluation_2 N X.Ω ((N : ℝ) • x) b from funext₂ D.eval_poly_one, he] at h
  refine Eq.trans (congrArg Matrix.det ?_) h
  ext t j
  simp only [trace_matrix_entry_trace_form_isolation_3, derivative_matrix, Matrix.submatrix_apply, Matrix.of_apply, one_mul, ← D.eval_poly_one,
    fun x => product_split_identity_matrix_quadratic_forms_3 fun s b => D.form s b x]

theorem trace_nondegenerate (h : dual_basis_integral_structure c δ ω) (N₀ : N ≠ 0) (hN : Even N) (ne : ∀ s, ∃ b,
    D.form s b a ≠ 0) :
    submatrix_determinant_matrix_quadratic_forms_2 (derivative_matrix (D.trace δ) a) ≠ 0 := by
  classical
  choose J left_kernel_of_one_minus_eps using ne
  obtain ⟨e, e₀, he⟩ := D.determinant_nonvanishing_trace_form_isolation N₀ a
  obtain ⟨I, hI⟩ := Function.ne_iff.1 (holds_for_even_n N₀ hN X.Ω X.symmetric_implies ((N : ℝ) • a))
  rw [trace_matrix_expansion_trace_form_isolation]
  refine h.constructed_matrix_permanent_nonzero i (Function.ne_iff.2 ⟨fun t => cast_succ_2 (fun s => J s.1) (I t), ?_⟩)
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun s _ => left_kernel_of_one_minus_eps s)) (mul_ne_zero e₀ hI)

omit [IsGalois ℚ L] in
private theorem trace_character_product_identity (h : dual_basis_integral_structure c δ ω) (J a) :
    ∑ j, i (ω j) * D.trace δ (j, J) a = ∏ s, D.form s (J s) a := by
  classical
  have key (u : L ≃ₐ[ℚ] L) : ∑ j, i (ω j) * i (u (δ j)) = if u = 1 then 1 else 0 := by
    refine (h.sum_eq i (i.comp u)).trans (if_congr ⟨fun e => AlgEquiv.ext fun x => ?_, fun e =>
      ?_⟩ rfl rfl)
    · exact i.injective (DFunLike.congr_fun e x).symm
    · rw [e]
      rfl
  simp only [trace, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, key]

omit [IsGalois ℚ L] in
theorem trace_proportionality_transfer (h : dual_basis_integral_structure c δ ω) (ne : ∀ s, ∃ b, D.form s b a ≠ 0) {z : ℂ}
    (e : (D.trace δ · a) = z • (D.trace δ · a')) :
    ∃ z' : ℂ, evaluation_2 N X.Ω ((N : ℝ) • a) = z' • evaluation_2 N X.Ω ((N : ℝ) • a') := by
  classical
  choose J left_kernel_of_one_minus_eps using ne
  have E₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s _ => left_kernel_of_one_minus_eps s
  refine ⟨z * (∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1},
    D.form s.1 (J s) a') / ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a,
    funext fun b => ?_⟩
  have h₁ := D.trace_character_product_identity h (cast_succ_2 (fun s => J s.1) b) a
  simp only [fun v => congrFun e v, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum,
    D.trace_character_product_identity h, product_split_identity_matrix_quadratic_forms_3 fun s b => D.form s b a, product_split_identity_matrix_quadratic_forms_3 fun s b => D.form s b a',
      D.eval_poly_one] at h₁
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff E₀, ← h₁]
  ring

theorem log_height_lower_bound_pi (h : dual_basis_integral_structure c δ ω) (N₀ : N ≠ 0) (hN : Even N) (modified_energy_functional : height_bound_property_matrix_quadratic_forms_3 g N c')
    (hy : lifts_to_algebra_hom i y (eval_quadratic_form_on_lattice N X.Ω)) (hp : ∀ s : L ≃ₐ[ℚ] L, lifts_to_algebra_hom i (s ∘ p) fun b =>
      D.form s b a) {π}
    (hπ : lifts_to_algebra_hom (algebraMap ℚ ℂ) π (submatrix_determinant_matrix_quadratic_forms_2 (derivative_matrix (D.trace δ) a))) :
    logHeight y / finrank ℚ L - (c' + (g + 1) * ((Fintype.card κ + finrank ℚ L) * c) : ℕ) +
      (g + 1) * logHeight (trace_product_def δ p) ≤ logHeight π := by
  classical
  rw [trace_matrix_expansion_trace_form_isolation] at hπ
  obtain ⟨Y, ⟨u, u₀, hu⟩, hY⟩ := h.galois_height_bound_with_matrix i (D.trace_matrix_entry_trace_form_isolation_3 a) hπ
  obtain ⟨e, e₀, he⟩ := D.determinant_nonvanishing_trace_form_isolation N₀ a
  have hx : lifts_to_algebra_hom i p (evaluation_2 N X.Ω ((N : ℝ) • a)) := by simpa only [D.eval_poly_one] using! hp 1
  choose f f₀ hf using hp
  have t₀ := holds_for_even_n N₀ hN X.Ω X.symmetric_implies ((N : ℝ) • a)
  have p₀ : p ≠ 0 := by
    rintro rfl
    obtain ⟨r, -, hr⟩ := hx
    refine t₀ (funext fun I => Matrix.det_eq_zero_of_column_eq_zero none fun t => ?_)
    simpa [evaluation_2] using congrFun hr (I t)
  obtain ⟨b, hb⟩ := Function.ne_iff.1 p₀
  let E (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → pair_of_fin_functions (Fin g) N) : L :=
    ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, s.1 (p (J s))
  have E₀ : E (fun _ => b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by simpa using hb
  have F₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => f₀ s
  have h₁ (J I) : u * i (Y fun t => cast_succ_2 J (I t)) =
      ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) * i (E J)) ^ (g + 1) *
        (e * matrix_extension N X.Ω ((N : ℝ) • a) I) := by
    refine (congrFun hu _).symm.trans ((he J I).trans ?_)
    simp only [fun s b => congrFun (hf s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Finset.prod_mul_distrib,
      E, map_prod]
  let w (I : Option (Fin g) → pair_of_fin_functions (Fin g) N) : L :=
    (Y fun t => cast_succ_2 (fun _ => b) (I t)) / E (fun _ => b) ^ (g + 1)
  have h₂ (I) : matrix_extension N X.Ω ((N : ℝ) • a) I =
      u / ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) ^ (g + 1) * e) * i (w I) := by
    have := (map_ne_zero i).2 E₀
    rw [map_div₀, map_pow, div_mul_div_comm, h₁, mul_pow]
    field_simp
  have w₀ : w ≠ 0 := fun z => t₀ (funext fun I => by simp [h₂, z])
  have h₃ (J I) : (Y fun t => cast_succ_2 J (I t)) = (E ^ (g + 1)) J * w I := by
    refine i.injective (mul_left_cancel₀ u₀ ?_)
    rw [h₁, h₂, map_mul, Pi.pow_apply, map_pow, mul_pow]
    field_simp
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h₄ : logHeight E + logHeight p = finrank ℚ L * logHeight p := by
    have k (s : L ≃ₐ[ℚ] L) : logHeight (fun b => s (p b)) = logHeight p :=
      (div_left_inj' d₀.ne').1 (log_height_extension_invariance (s : L →+* L) p)
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const,
      Fintype.sum_eq_add_sum_subtype_ne _ 1, add_comm,
      logHeight_fun_prod_eq (x := fun (s : {s : L ≃ₐ[ℚ] L // s ≠ 1}) b => s.1 (p b))
        fun s => Function.ne_iff.2 ⟨b, by simpa using hb⟩]
    simp only [k]
  have h₅ := logHeight_comp_le (fun (q : (_ → pair_of_fin_functions (Fin g) N) × (_ →
    pair_of_fin_functions (Fin g) N)) t => cast_succ_2 q.1 (q.2 t)) Y
  simp only [Function.comp_def, h₃] at h₅
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨fun _ => b, pow_ne_zero _ E₀⟩) w₀,
    logHeight_pow] at h₅
  have h₆ := modified_energy_functional L i X.Ω _ y p w X.symmetric_implies hy hx ⟨_,
    div_ne_zero u₀ (mul_ne_zero (pow_ne_zero _ F₀) e₀), funext h₂⟩
  have h₇ := mul_le_mul_of_nonneg_left (h.log_height_determinant_bound p) (show (0 : ℝ) ≤ finrank ℚ L *
    (g + 1) by positivity)
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le, div_le_iff₀ d₀]
  rw [Fintype.card_option, Fintype.card_fin] at hY
  push_cast at h₅ h₇ hY ⊢
  linear_combination h₅ + h₆ + h₇ + hY - (g + 1) * h₄

end abelian_scheme_data.hermitian_form_structure_matrix_quadratic_forms_3

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Height Module

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem abelian_scheme_data.denominator_clearing_pair_valuation_construction.encard_finite_order_bounded (val_ev_dominated_by_const : elimination_height_bounds.growth_valuation_discriminant_bounds e C) (modified_energy_functional : height_bound_property_matrix_quadratic_forms_3 g N c)
    (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : abelian_scheme_data g k ⊤} (sep : X.denominator_clearing_pair_valuation_construction r) (r₀ : r ≠ 0) (hd : d = factorial_bound_gkn g k N)
    (hn : n = degree_bound_formula_matrix_quadratic_forms_4 g k N d) (hr : (scaled_degree_expression e N d n).factorial ∣ r) :
      X.greedy_fix.encard ≤ ((2 * 3 ^ composite_degree_bound_matrix_quadratic_forms g d n c
      (∑ m ∈ Finset.range (effective_bound_composition e n (polynomial_n_r_bound n * d + 1)),
        C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.finite_covering_of N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := existence_doubled_dual_basis L
  have hF : degree_bound_formula_matrix_quadratic_forms_2 (finrank ℚ L) ≤ degree_bound_formula_matrix_quadratic_forms_2 d := by
    unfold degree_bound_formula_matrix_quadratic_forms_2
    gcongr
  choose a ha using fun m : X.greedy_fix => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : lifts_to_algebra_hom i (p b hb) (evaluation_2 N X.Ω ((N : ℝ) • cast_rat_to_real_pair b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.eval_poly_one · (cast_rat_to_real_pair b))).symm.trans h.2⟩
  have ne (b : rational_pair_type (Fin g)) (hb : (b : rational_pair_type (Fin g) ⧸ X.lattice) ∈ X.greedy_fix) (s) :
    ∃ l, D.form s l (cast_rat_to_real_pair b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', infinite_place_coefficient_data, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (nonzero_matrix_quadratic_forms_3 X.symmetric_implies even N₀ ((N : ℝ) • cast_rat_to_real_pair b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero infinite_place_coefficient_data fun z => hl (by
      simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : rational_pair_type (Fin g)) : rational_pair_type (Fin g) ⧸ X.lattice) ∈ X.greedy_fix :=
    fun σ => map_zero _
  have hy : lifts_to_algebra_hom i (p 0 zero) (eval_quadratic_form_on_lattice N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [equals_matrix_quadratic_forms X.symmetric_implies, show cast_rat_to_real_pair (0 : rational_pair_type (Fin g)) = 0 by
      ext <;> simp [cast_rat_to_real_pair]]
    simp [gauss_kernel_twist, eval_quadratic_form_on_lattice, symplectic_form_gaussian_sum_identities, complex_exp_zero]
  choose J left_kernel_of_one_minus_eps using ne 0 zero
  have hE := D.product_function_bound 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 :=
    fun z => Finset.prod_ne_zero_iff.2 (fun s _ => left_kernel_of_one_minus_eps s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.trace_is_isolated δ
  have mem (m : X.greedy_fix) : (a m : rational_pair_type (Fin g) ⧸ X.lattice) ∈ X.greedy_fix := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) →
    pair_of_fin_functions (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, card_matrix_quadratic_forms,
      Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, degree_bound_formula_matrix_quadratic_forms_4, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) :
    logHeight (trace_product_def δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * degree_bound_formula_matrix_quadratic_forms_2 d : ℕ) := by
    have h₁ := frame.log_height_determinant_bound (p b hb)
    have h₂ := log_height_comparison X.symmetric_implies N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := lattice_scaling_exists b
      obtain ⟨l, hl⟩ := lattice_membership_via_embedding.1 hm
      exact_mod_cast condition_smul_closed (a := cast_rat_to_real_pair b) ⟨m, l, m₀, .trans (by
        ext <;> simp [cast_rat_to_real_pair]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg)
      (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := ax_lindemann_weierstrass_bound val_ev_dominated_by_const (n := n) (r := polynomial_n_r_bound n * d + 1) (p := fun (x : {x | ∀ s, ∃ b,
    D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => derivative_matrix (D.trace δ) x) (abelian_scheme_data.evaluation_map_property theta hE E₀ hS)
    (fun j Q hQ z x => homogeneous_polynomial_euler_identity_2 (fun l => (theta l).1) hQ
      (abelian_scheme_data.vanishing_on_support_implies_vanishing theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.trace_nondegenerate frame N₀ even x.2)
    (fun f => (abelian_scheme_data.existence_nonvanishing_homogeneous_polynomial_matrix_quadratic_forms_4 theta (by positivity) f).imp fun _ q =>
      ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, degree_bound_formula_matrix_quadratic_forms_4]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold tower_exponent_bound_matrix_quadratic_forms
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : rational_pair_type (Fin g) // (b : rational_pair_type (Fin g) ⧸ X.lattice) ∈ X.greedy_fix} =>
      ⟨cast_rat_to_real_pair b, ne b b.2⟩)
    (fun b => D.trace_proportional_to_form δ (hp b b.2))
    (fun j hj Q hQ z x => sep.eval_zero_of_aeval_zero r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * degree_bound_formula_matrix_quadratic_forms_2 d) : ℕ)) (by
      positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.log_height_lower_bound_pi frame N₀ even modified_energy_functional hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (cardinality_bound_via_height (X.abelian_torsion_bound (mul_ne_zero X.ne_zero N₀))
    (x := fun m => trace_product_def δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz =>
      ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.trace_proportional_to_form δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.trace_nondegenerate frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [composite_degree_bound_matrix_quadratic_forms, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.trace_proportional_to_form δ (hp _ (mem m))
    obtain ⟨κ', infinite_place_coefficient_data, hκ'⟩ := D.trace_proportional_to_form δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.trace_proportionality_transfer frame (ne _ (mem m)) (z := κ * z / κ') (a' :=
      cast_rat_to_real_pair (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := proportional_theta_implies_lattice_shift X.symmetric_implies N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (lattice_membership_via_embedding.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [cast_rat_to_real_pair, mul_sub]

theorem inverse_bounded (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k =>
    f (g, k)).sum).sum,
    fun hf => computable_function_closure_alt.computable_list_sum_computable_function_closure_alt (computable_function_closure_alt.computable_list_map_computable_function_closure_alt (by
      fun_prop) (computable_function_closure_alt.computable_list_sum_computable_function_closure_alt (computable_function_closure_alt.computable_list_map_computable_function_closure_alt (by
        fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (le_sum_range_map_matrix_quadratic_forms_3 (fun k => f (g, k)) (by omega)).trans (le_sum_range_map_matrix_quadratic_forms_3
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

end matrix_quadratic_forms

end
