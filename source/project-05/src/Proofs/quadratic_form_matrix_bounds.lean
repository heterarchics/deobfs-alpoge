import Proofs.quadratic_form_approximation

open multivariate_polynomial_homogeneous.computable_height_bounds
namespace quadratic_form_bounds

open Matrix

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P : Matrix κ κ ℝ} {b ρ t : ℕ}

omit [DecidableEq κ] in
private theorem quadratic_form_nonneg_on_posdef (h : P.PosDef) (x : κ → ℝ) : 0 ≤ gen_element_of_index_schanuel_main_existence P x := by
  simpa [gen_element_of_index_schanuel_main_existence] using h.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq κ] in
private theorem matrix_vec_mul_coe_commute (g : Matrix κ κ ℤ) (z : κ → ℤ) :
    ((↑) ∘ (g *ᵥ z) : κ → ℝ) = g.map (↑) *ᵥ ((↑) ∘ z) :=
      funext fun i => by simp [mulVec, dotProduct]

private theorem matrix_product_entry_bound_quadratic_form_bounds_2_3 (ht : Fintype.card κ ≤ t) (l : List (Matrix κ κ ℤ))
    (h : ∀ x ∈ l, ∀ i j, (x i j).natAbs ≤ b) (i j : κ) :
      (l.prod i j).natAbs ≤ (t * b + 1) ^ l.length := by
  induction l generalizing i j with
  | nil => rw [List.prod_nil, one_apply]; split_ifs <;> simp
  | cons x l ih =>
    rw [List.prod_cons, mul_apply, List.length_cons, pow_succ']
    refine (Int.natAbs_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (b * (t * b + 1) ^ l.length) fun k _ => ?_).trans ?_)
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (h x (.head _) i k) (ih (fun y m => h y (.tail _ m)) k j)
    · rw [smul_eq_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ht).trans (Nat.le_succ _))

omit [DecidableEq κ] in
private theorem quadratic_form_bound_quadratic_form_bounds_2 (ht : Fintype.card κ ≤ t) (h : P.PosDef) {g : Matrix κ κ ℤ}
    (hg : ∀ i, gen_element_of_index_schanuel_main_existence P ((↑) ∘ gᵀ i) ≤ ρ) {z : κ → ℤ} (hz : ∀ i, (z i).natAbs ≤ b) :
    gen_element_of_index_schanuel_main_existence P ((↑) ∘ (g *ᵥ z)) ≤ (t * t * (b * b * ρ) : ℕ) := by
  have two (x y : κ → ℝ) (p : gen_element_of_index_schanuel_main_existence P x ≤ ρ) (q : gen_element_of_index_schanuel_main_existence P y ≤ ρ) : |x ⬝ᵥ P *ᵥ y| ≤ ρ := by
    have s : y ⬝ᵥ P *ᵥ x = x ⬝ᵥ P *ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, show Pᵀ = P from h.1]
    have u := quadratic_form_nonneg_on_posdef h (x + y)
    have v := quadratic_form_nonneg_on_posdef h (x - y)
    simp only [gen_element_of_index_schanuel_main_existence, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub, s] at *
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e : ((↑) ∘ (g *ᵥ z) : κ → ℝ) = ∑ i, (z i : ℝ) • ((↑) ∘ gᵀ i) :=
    funext fun i => by simp [mulVec, dotProduct, mul_comm]
  have c (i) : |(z i : ℝ)| ≤ b := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hz i
  rw [e, gen_element_of_index_schanuel_main_existence, mulVec_sum, sum_dotProduct]
  refine (Finset.sum_le_card_nsmul _ _ (t * (b * b * ρ) : ℝ) fun i _ => ?_).trans ?_
  · rw [dotProduct_sum]
    refine (Finset.sum_le_card_nsmul _ _ (b * b * ρ : ℝ) fun j _ =>
      (le_abs_self _).trans ?_).trans ?_
    · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
        mul_assoc]
      gcongr
      exacts [c i, c j, two _ _ (hg i) (hg j)]
    · rw [nsmul_eq_mul, Finset.card_univ]
      gcongr
  · rw [nsmul_eq_mul, Finset.card_univ]
    push_cast
    rw [mul_assoc (t : ℝ)]
    gcongr

end

theorem computable_aux_expression : Computable aux_t_expression_b_quadratic_form_bounds_2 := by
  have c : Computable t_bound_exponent := by unfold t_bound_exponent; fun_prop
  have S : Computable₂ rho_t_bound := by unfold Computable₂ rho_t_bound; fun_prop
  have b : Computable height_bound_sq_times_dim :=
    computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id .id)
    (computable_function_closure_alt.computable_add_computable_function_closure_alt .id c)
  have e : Computable aux_t_expression_a :=
    S.comp .id (computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt
      (computable_function_closure_alt.computable_add_computable_function_closure_alt (.const 1) (computable_function_closure_alt.computable_pow_computable_function_closure_alt .id
      (.const 2))) (computable_function_closure_alt.computable_add_computable_function_closure_alt (.const 2)
      (S.comp .id (computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt
        (.const 2) .id) (computable_function_closure_alt.computable_add_computable_function_closure_alt .id c))))) b)
  have p : Computable exponent_bound_quadratic_form_bounds_2 :=
    computable_function_closure_alt.computable_pow_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id e) (.const 1))
    (computable_function_closure_alt.computable_pow_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt
      (computable_function_closure_alt.computable_mul_computable_function_closure_alt (.const 2) e) (.const 1))
      (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id .id)))
  exact S.comp .id (computable_function_closure_alt.computable_add_computable_function_closure_alt b (computable_function_closure_alt.computable_mul_computable_function_closure_alt
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id .id) (computable_function_closure_alt.computable_mul_computable_function_closure_alt
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt p p) b)))

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ] {A : σ → Matrix κ κ ℤ} {adj : σ →
    σ} {t : ℕ}
  {P Q : Matrix κ κ ℝ}

attribute [local irreducible] rho_t_bound height_bound_sq_times_dim aux_t_expression_a exponent_bound_quadratic_form_bounds_2 t_bound_exponent

private theorem finite_bounded_matrix_family (hκ : Fintype.card κ ≤ t) (hσ : Fintype.card σ ≤ t) (b : ℕ) :
    ∃ C : Finset (σ → Matrix κ κ ℤ), C.card ≤ (2 * b + 1) ^ (t * (t * t)) ∧
      ∀ x : σ → Matrix κ κ ℤ, (∀ a i j, (x a i j).natAbs ≤ b) → x ∈ C := by
  classical
  let C : Finset (σ → κ → κ → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Fintype.piFinset fun _ =>
      Finset.Icc (-b : ℤ) b
  have c : C.card ≤ (2 * b + 1) ^ (t * (t * t)) := by
    simp only [C, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
      ← pow_mul]
    rw [show ((b : ℤ) + 1 - -b).toNat = 2 * b + 1 by omega]
    exact Nat.pow_le_pow_right (by
      omega) ((Nat.mul_le_mul (Nat.mul_le_mul hκ hκ) hσ).trans_eq (mul_assoc _ _ _))
  have m (x : σ → κ → κ → ℤ) (h : ∀ a i j, (x a i j).natAbs ≤ b) : x ∈ C := by
    simpa only [C, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs,
      Nat.cast_le] using h
  exact ⟨C, c, m⟩

private theorem unit_conjugation_bound (hκ : Fintype.card κ ≤ t) (hσ : Fintype.card σ ≤ t)
    (hP : pos_def_separated_adjoint_bounded A adj t P)
    (hQ : pos_def_separated_adjoint_bounded A adj t Q) (p : section_data t P) (q : section_data t Q) :
      ∃ u g : Matrix κ κ ℤ, IsUnit u ∧ IsUnit g ∧
      (∀ a, u * A a = A a * u) ∧ (∀ i, gen_element_of_index_schanuel_main_existence P ((↑) ∘ gᵀ i) ≤ height_bound_sq_times_dim t) ∧
        ∀ i, gen_element_of_index_schanuel_main_existence Q ((↑) ∘ (u * g)ᵀ i) ≤ (t * t * (exponent_bound_quadratic_form_bounds_2 t * exponent_bound_quadratic_form_bounds_2 t * height_bound_sq_times_dim t) :
          ℕ) := by
  classical
  have up {F : Matrix κ κ ℝ} (h : section_data t F) : section_data (t + t_bound_exponent t) F :=
    h.imp fun _ k => ⟨k.1, fun i => (k.2 i).trans (Nat.cast_le.2 (Nat.le_add_right _ _))⟩
  obtain ⟨n, F, rfl, rfl, adm, step⟩ := inverse_limit_existence hκ (Nat.le_add_left _ t) hP hQ (up p) (up q)
  choose! g₀ unit short using fun i (h : i ≤ n) =>
    unimodular_matrix_existence hκ (adm i h).1.posDef (adm i h).2
  rw [← height_bound_sq_times_dim] at short
  obtain ⟨g, hg⟩ : ∃ g : ℕ → (Matrix κ κ ℤ)ˣ, ∀ i ≤ n, (g i : Matrix κ κ ℤ) = g₀ i :=
    ⟨fun i => if h : i ≤ n then (unit i h).unit else 1, fun i h => by simp [h]⟩
  have small (i) (h : i ≤ n) {x : Matrix κ κ ℤ} {c : ℕ}
      (hc : c ≤ t ^ 2 + (2 + rho_t_bound t (2 * t * (t + t_bound_exponent t))))
      (k : ∀ j, gen_element_of_index_schanuel_main_existence (F i) ((↑) ∘ xᵀ j) ≤ c * height_bound_sq_times_dim t) (j l) :
        ((((g i)⁻¹).1 * x) j l).natAbs ≤ aux_t_expression_a t := by
    rw [aux_t_expression_a]
    refine integer_solution_bound hκ (adm i h).1.posDef (adm i h).1.separated (g := g₀ i)
      (z := (((g i)⁻¹).1 * x)ᵀ l)
      ((isUnit_iff_isUnit_det _).1 (unit i h)).ne_zero (fun j => (short i h j).trans ?_) ?_ j
    · exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)
    · rw [← hg i h, show (g i).1 *ᵥ (((g i)⁻¹).1 * x)ᵀ l = xᵀ l from
        congrFun (congrArg transpose (Units.mul_inv_cancel_left (g i) x)) l]
      exact (k l).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))
  obtain ⟨C, card, main_construction_lemma⟩ := finite_bounded_matrix_family hκ hσ (aux_t_expression_a t)
  refine Exists.elim (group_factorization_bound
    ((Submonoid.centralizer (Set.range A)).units) {x | ∀ i j, ((x⁻¹).1 i j).natAbs ≤ aux_t_expression_a t}
    (fun x a => (x⁻¹).1 * (A a * x)) (fun x y h => ?_) (fun u hu x => ?_) C n g (fun i h =>
      ?_) fun i h => ?_)
    fun u ⟨hu, l, len, mem, e⟩ => ?_
  · refine Submonoid.mem_units_of_val_mem_inv_val_mem _ ?_ ?_ <;> rintro _ ⟨a, rfl⟩
    · have := congrFun h a
      simp only [Units.val_mul]
      rw [← mul_assoc, ← Units.mul_inv_cancel_left y (A a * y), ← this]
      simp only [mul_assoc, Units.mul_inv, mul_one]
    · have := congrFun h a
      simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul]
      rw [← mul_assoc, ← Units.mul_inv_cancel_left x (A a * x), this]
      simp only [mul_assoc, Units.mul_inv, mul_one]
  · refine funext fun a => ?_
    simp only [_root_.mul_inv_rev, Units.val_mul]
    rw [← mul_assoc (A a), show A a * u = u * A a from hu.1 _ ⟨a, rfl⟩, mul_assoc, mul_assoc,
      Units.inv_mul_cancel_left]
  · refine main_construction_lemma _ fun a => small i h (Nat.le_add_right _ _) fun j => ?_
    rw [hg i h, show (A a * g₀ i)ᵀ j = A a *ᵥ (g₀ i)ᵀ j from rfl, matrix_vec_mul_coe_commute]
    exact ((adm i h).1.bounded a _).trans (by push_cast; gcongr; exact short i h j)
  · simp only [Set.mem_ofPred_eq, _root_.mul_inv_rev, inv_inv, Units.val_mul]
    refine small (i + 1) h (Nat.le_add_left _ _) fun j => (step i h _).trans ?_
    rw [hg i h.le]
    push_cast
    gcongr
    exact short i h.le j
  · have e' : u.1 * g₀ 0 = g₀ n * (l.reverse.map fun x => (x⁻¹).1).prod := by
      rw [← hg n le_rfl, ← hg 0 n.zero_le, e, show (l.reverse.map fun x =>
        (x⁻¹).1).prod = (l.prod⁻¹).1 by
        rw [List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, List.map_reverse,
          List.map_reverse, List.map_map]
        rfl, ← Units.val_mul (u * g 0 * l.prod), mul_inv_cancel_right, Units.val_mul]
    refine ⟨u, g₀ 0, u.isUnit, unit 0 n.zero_le, fun a => (hu.1 _ ⟨a, rfl⟩).symm, short 0 n.zero_le,
      fun i => ?_⟩
    rw [e']
    generalize hw : (l.reverse.map fun x => (x⁻¹).1).prod = w
    rw [show (g₀ n * w)ᵀ i = g₀ n *ᵥ wᵀ i from rfl]
    refine quadratic_form_bound_quadratic_form_bounds_2 hκ hQ.posDef (short n le_rfl) fun j => ?_
    rw [transpose_apply, ← hw, exponent_bound_quadratic_form_bounds_2]
    refine (matrix_product_entry_bound_quadratic_form_bounds_2_3 hκ _ (List.forall_mem_map.2 fun x m =>
      mem x (List.mem_reverse.1 m)) j i).trans ?_
    rw [List.length_map, List.length_reverse]
    exact Nat.pow_le_pow_right (by omega) (len.trans card)

theorem unit_exists_in_ring (hκ : Fintype.card κ ≤ t) (hσ : Fintype.card σ ≤ t) (hP : pos_def_separated_adjoint_bounded A adj t P)
    (hQ : pos_def_separated_adjoint_bounded A adj t Q) (p : section_data t P) (q : section_data t Q) : ∃ u : Matrix κ κ ℤ, IsUnit u ∧
      (∀ a, u * A a = A a * u) ∧ ∀ x, gen_element_of_index_schanuel_main_existence Q (u.map (↑) *ᵥ x) ≤ aux_t_expression_b_quadratic_form_bounds_2 t * gen_element_of_index_schanuel_main_existence P x := by
  obtain ⟨u, g, hu, hg, comm, h₁, h₂⟩ := unit_conjugation_bound hκ hσ hP hQ p q
  have pos : ((u.map ((↑) : ℤ → ℝ))ᵀ * Q * u.map ((↑) : ℤ → ℝ)).PosDef :=
    hQ.posDef.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit
      (hu.map (Int.castRingHom ℝ).mapMatrix))
  have val (x) :
    gen_element_of_index_schanuel_main_existence ((u.map ((↑) : ℤ → ℝ))ᵀ * Q * u.map ((↑) : ℤ → ℝ)) x = gen_element_of_index_schanuel_main_existence Q (u.map (↑) *ᵥ x) := by
    simp only [gen_element_of_index_schanuel_main_existence, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine ⟨u, hu, comm, fun x =>
    (val x).ge.trans (main_approximation_result_quadratic_form_bounds_2_3 hκ pos hP.posDef hP.separated (x := gᵀ)
    (det_transpose g ▸ ((isUnit_iff_isUnit_det _).1 hg).ne_zero) (fun i => ?_)
    (fun i => (h₁ i).trans (Nat.cast_le.2 (Nat.le_add_right _ _))) x)⟩
  rw [val, ← matrix_vec_mul_coe_commute]
  exact (h₂ i).trans (Nat.cast_le.2 (Nat.le_add_left _ _))

end quadratic_form_bounds
