import Proofs.k_data_frame_bundle

open Matrix Set derivation_approximation_framework transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J
namespace ideal_saturation_main_theorems.K
namespace nonarchimedean_valuation_matrix_determinant
section
variable {L ι : Type} [Field L] {v : AbsoluteValue L ℝ}
theorem nonarchimedean_sum_bound_nonarchimedean_valuation_matrix_determinant (nonarchimedean_valuation_sum_bound : IsNonarchimedean v) {s : Finset ι} {f : ι → L} {B : ℝ} (e_base_sequence : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (fun x => v x ≤ B) (fun a b p q => (nonarchimedean_valuation_sum_bound a b).trans (max_le p q)) (by simpa using e_base_sequence) h
theorem unit_valuation_one_nonarchimedean_valuation_matrix_determinant (u : ℤˣ) : v ((u : ℤ) : L) = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
variable [Fintype ι] [DecidableEq ι]
theorem nonarchimedean_determinant_bound_nonarchimedean_valuation_matrix_determinant (nonarchimedean_valuation_sum_bound : IsNonarchimedean v) {A : Matrix ι ι L} {t : ι → ℝ} (h : ∀ i j, v (A i j) ≤ t j) : v A.det ≤ ∏ j, t j := by
  rw [det_apply']
  refine nonarchimedean_sum_bound_nonarchimedean_valuation_matrix_determinant nonarchimedean_valuation_sum_bound (Finset.prod_nonneg fun j _ => (v.nonneg _).trans (h j j)) fun σ _ => ?_
  rw [map_mul, unit_valuation_one_nonarchimedean_valuation_matrix_determinant, one_mul, map_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => h _ j
theorem F_variance_equals_norm (A : Matrix ι ι L) : hermitian_norm v A = v A.det := by
  have : Nonempty (ι → ι) := ⟨id⟩
  refine le_antisymm (ciSup_le fun I => ?_) (le_ciSup (f := fun I : ι → ι => v (A.submatrix I id).det) (Finite.bddAbove_range _) id)
  by_cases h : Function.Injective I
  · exact ((congrArg v (det_permute (Equiv.ofBijective I (Finite.injective_iff_bijective.1 h)) A)).trans (by rw [map_mul, unit_valuation_one_nonarchimedean_valuation_matrix_determinant, one_mul])).le
  obtain ⟨a, b, e, n⟩ := Function.not_injective_iff.1 h
  rw [det_zero_of_row_eq n (funext fun j => by simp [e]), map_zero]
  exact v.nonneg _
end
theorem parametrized_family_existence (main_result_6_2 : dense_implies_nonempty_extension) {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {r : ℕ} (poly_f : 0 < r) {Ω : IntermediateField k E} {y : Fin r → E}
    {D : Fin r → Derivation Ω E E} (f : tangent_space_structure y D) (η : Derivation k E E) (h : ∀ a ∈ Ω, η a = 0) (a : E) : η a = ∑ j, η (y j) * D j a := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let δ : Derivation Ω E E := .mk' ⟨η.toLinearMap.toAddHom, fun c x => by
    change η (c.1 * x) = c.1 * η x
    rw [η.leibniz, h c c.2, smul_zero, add_zero, smul_eq_mul]⟩ η.leibniz
  have e (x) : (δ - ∑ j, η (y j) • D j) x = η x - ∑ j, η (y j) * D j x := by
    rw [Derivation.sub_apply, ← Derivation.coeFnAddMonoidHom_apply (∑ j, η (y j) • D j), map_sum, Finset.sum_apply]
    rfl
  have := (main_result_6_2 Ω E f.fg (Fin r) y f.tb).1.unique (⟨f.fg, f.tb, fun i j => by rw [Derivation.add_apply, e]; simp [f.dual]⟩ : tangent_space_structure y fun i => D i + (δ - ∑ j, η (y j) • D j)) f
  rw [← sub_eq_zero, ← e, add_eq_left.1 (congrFun this ⟨0, poly_f⟩), Derivation.zero_apply]
end nonarchimedean_valuation_matrix_determinant
open nonarchimedean_valuation_matrix_determinant
theorem opaque_proposition_implication_derivation_valuation_framework : k_data_bundle_structure → nonexistence_under_flatness := by
  rintro o k E _ _ _ _ n z D₀ μ X f₀ - r η c ε Ω y D poly_f torus_section sym_implies f ⟨m, m0, l, b, γ, hγ, W⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have ch (i a) := parametrized_family_existence o.main_result_6_2 poly_f f (η i) (fun a h => sym_implies a h i) a
  have delta_ne_zero : wronskian_2x2 η y ≠ 0 := fun h => by
    obtain ⟨w, kronecker_delta_index, e⟩ := exists_vecMul_eq_zero_iff.2 h
    refine kronecker_delta_index (funext (Fintype.linearIndependent_iff.1 torus_section.ind w (Derivation.ext fun a => ?_)))
    rw [← Derivation.coeFnAddMonoidHom_apply (∑ j, w j • η j), map_sum, Finset.sum_apply]
    change ∑ i, w i * η i a = 0
    simp only [ch _ a, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, show ∑ i, w i * η i (y j) = 0 from congrFun e j, zero_mul]
  let e := algebraMap E (AlgebraicClosure E)
  have key (p) (u : Fin r → E) (t : Fin r → ℝ) (t0 : ∀ j, 0 ≤ t j) (h : ∀ i j, X.A.v p (X.ξ p i (e (u j))) ≤ t j) :
      X.A.v p (c p).det * X.A.v p (e (wronskian_2x2 η y)) * X.A.v p (e (wronskian_2x2 D u)) ≤ ∏ j, t j := by
    choose κ hκ matrix_property using torus_section.lattice p
    have q : (of fun i j => η i (u j)) = (of fun i j => η i (y j)) * of fun i j => D i (u j) := Matrix.ext fun i j => ch i (u j)
    rw [mul_assoc, ← map_mul, ← map_mul, ← map_mul, wronskian_2x2, wronskian_2x2, ← det_mul, ← q, RingHom.map_det, ← det_mul]
    refine nonarchimedean_determinant_bound_nonarchimedean_valuation_matrix_determinant (X.A.nonarchimedean_valuation_sum_bound p) fun i j => le_of_eq_of_le (congrArg _ (matrix_property i (u j)).symm) (nonarchimedean_sum_bound_nonarchimedean_valuation_matrix_determinant (X.A.nonarchimedean_valuation_sum_bound p) (t0 j) fun s _ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left ((X.A.v p).nonneg _) (hκ i s).2).trans (h s j)
  have mem (p a) : X.A.v p (e a) ≤ 1 ↔ a ∈ X.O p := by
    have := (X.germ p).val a 1
    rwa [map_one, map_one, map_one, ValuationSubring.valuation_le_one_iff] at this
  have scalar_mul_filtration_step (p i a) (h : a ∈ X.O p) : X.A.v p (X.ξ p i (e a)) ≤ 1 := ((X.germ p).keep i _ ((X.germ p).sub a)).2 ((mem p a).2 h)
  have pos (p) : 0 < X.A.v p (c p).det * X.A.v p (e (wronskian_2x2 η y)) := mul_pos ((X.A.v p).pos (torus_section.adelic_gauge_prop.1 p)) ((X.A.v p).pos ((map_ne_zero e).2 delta_ne_zero))
  have mollified_bound (p M g w) (u : Fin r → E) (t : ℝ) (h : (X.O p).valuation g ≤ (X.O p).valuation w * (X.O p).valuation (wronskian_2x2 D u) ^ M)
      (q : X.A.v p (c p).det * X.A.v p (e (wronskian_2x2 η y)) * X.A.v p (e (wronskian_2x2 D u)) ≤ t) : X.A.v p (e g) * (X.A.v p (c p).det * X.A.v p (e (wronskian_2x2 η y))) ^ M ≤ X.A.v p (e w) * t ^ M := by
    rw [← map_pow, ← map_mul, ← (X.germ p).val, map_mul, map_mul, map_pow, map_pow] at h
    refine (mul_le_mul_of_nonneg_right h (pow_pos (pos p) M).le).trans ?_
    rw [mul_assoc, ← mul_pow, mul_comm (X.A.v p (e (wronskian_2x2 D u)))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (pos p).le ((X.A.v p).nonneg _)) q M) ((X.A.v p).nonneg _)
  have nat_index_eq (p) (u : Fin r → E) (h : ∀ j, u j ∈ X.O p) := (key p u (fun _ => 1) (fun _ => zero_le_one) fun i j => scalar_mul_filtration_step p i _ (h j)).trans_eq Finset.prod_const_one
  have loc (M G) (g : type_g D μ M (fun _ => 1) G) (g' : ∀ O (n : ℕ) (u : Fin n → E) i, transcendence_basis_special_element k O u i → ¬ reduction_valuation_roth.Over Ω O → tale_point_data D O M G (O.valuation (γ O))) (p) :
      X.A.v p (e G) * (X.A.v p (c p).det * X.A.v p (e (wronskian_2x2 η y))) ^ M ≤ max 1 (X.A.v p (e (γ (X.O p)))) := by
    obtain ⟨u, i, D', s, adjugate_times_eval, un, f', hξ, s1, s2⟩ := (X.germ p).frame
    by_cases fiber_over_set : reduction_valuation_roth.Over Ω (X.O p)
    swap
    · obtain ⟨u', h, q⟩ := g' _ _ u i adjugate_times_eval fiber_over_set
      simpa using le_max_of_le_right (b := 1) (mollified_bound p M G _ u' 1 q (nat_index_eq p u' h))
    have height_data_distance : derivation_on_ideal_derivation_extension_algebraic Ω (X.O p) := ⟨(o.valuation_extension_property_instance k E f₀.fg _ _ u i adjugate_times_eval).1.1, fiber_over_set⟩
    have pi_ne_zero_3 : 0 < X.A.v p (e (u i)) := (X.A.v p).pos ((map_ne_zero e).2 un.1)
    have h_valuation_lt_one : X.A.v p (e (u i)) < 1 := not_le.1 fun h => un.2.1.not_ge (by simpa using ((X.germ p).val 1 (u i)).1 (by simpa using h))
    obtain h | ⟨u', i', valuation_subring_approximation_truncation, representation_data_extension⟩ := o.div_valuation_eq_one Ω E f.fg _ y D f _ height_data_distance
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pos p) h_valuation_lt_one
      obtain ⟨u', h, q⟩ := h (u i ^ N)⁻¹
      have := mollified_bound p 1 (u i ^ N)⁻¹ 1 u' 1 (by rwa [map_one]) (nat_index_eq p u' h)
      simp only [map_inv₀, map_pow, pow_one, map_one, mul_one, inv_mul_le_one₀ (pow_pos pi_ne_zero_3 N)] at this
      exact (hN.not_ge this).elim
    have πs : X.A.v p (e (u i)) ≤ X.A.v p s := (pow_le_pow_iff_left₀ pi_ne_zero_3.le ((X.A.v p).nonneg s) (Nat.pos_iff_ne_zero.1 (le_max_right (μ (X.O p)) 1))).1
      ((pow_le_pow_of_le_one pi_ne_zero_3.le h_valuation_lt_one.le (Nat.sub_le _ _)).trans s2.ge)
    have := mollified_bound p M (G * u i ^ (M - M ⌈/⌉ μ (X.O p))) 1 u' (X.A.v p s) (by rw [map_one]; exact ((o.height_function_diameter_properties_from_analyticity Ω E f.fg _ y D f _ height_data_distance).2.1 u' i' _ _ _ valuation_subring_approximation_truncation representation_data_extension).1 (g _ height_data_distance _ un))
      ((key p u' (fun j => if j = i' then X.A.v p s else 1) (fun j => by split_ifs; exacts [(X.A.v p).nonneg s, zero_le_one]) fun a j => ?_).trans_eq (by simp))
    · rw [map_one, map_one, one_mul, map_mul, map_mul, map_pow, map_pow, mul_right_comm] at this
      exact le_max_of_le_left ((mul_le_iff_le_one_left (pow_pos pi_ne_zero_3 _)).1 (this.trans (s1 M)))
    split_ifs with h
    swap
    · exact scalar_mul_filtration_step p a _ ((o.valuation_extension_property_instance Ω E f.fg _ _ u' i' valuation_subring_approximation_truncation).2.1 j)
    have w : u' i' / u i ∈ X.O p := by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (un.2.2 _ representation_data_extension.2.1) zero_le
    rw [h, ← div_mul_cancel₀ (u' i') un.1, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine ((X.A.nonarchimedean_valuation_sum_bound p) _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · refine (mul_le_of_le_one_left ((X.A.v p).nonneg _) ((mem p _).2 w)).trans ?_
      rw [hξ, f'.dual]
      split_ifs <;> simp
    exact (mul_le_of_le_one_right pi_ne_zero_3.le (scalar_mul_filtration_step p a _ w)).trans πs
  have sl := torus_section.slope r 1 (by rw [transpose_one]; exact linearIndependent_rows_of_det_ne_zero (by simp)) (by simp)
  simp only [degree_2, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, F_variance_equals_norm] at sl
  have h_eps_r_pos : 0 < ε * r := mul_pos torus_section.pos (Nat.cast_pos.2 poly_f)
  obtain ⟨s, hs⟩ := exists_nat_gt ((∑ᶠ p, Real.log (max 1 (X.A.v p (e (γ (X.O p)))))) / (ε * r))
  obtain ⟨G, germ_at_zero, g, g'⟩ := W s
  have x0 := mul_ne_zero germ_at_zero (pow_ne_zero (m * (s + 1)) delta_ne_zero)
  have pr := X.A.prod _ x0
  have fn := (((X.A.fin (G * wronskian_2x2 η y ^ (m * (s + 1)))).union (X.A.fin (G * wronskian_2x2 η y ^ (m * (s + 1)))⁻¹)).union torus_section.adelic_gauge_prop.2).union (finite_iUnion fun i => X.A.fin (b i))
  simp only [X.emb] at pr fn
  rw [finsum_eq_sum_of_support_subset _ (s := fn.toFinset) fun p h => ?_] at pr sl hs
  · have := Finset.sum_le_sum fun p (_ : p ∈ fn.toFinset) => show Real.log (X.A.v p (e (G * wronskian_2x2 η y ^ (m * (s + 1))))) + (m * (s + 1) : ℕ) * Real.log (X.A.v p (c p).det) ≤ _ from
      le_of_eq_of_le (by
        rw [← Real.log_pow, ← Real.log_mul ((X.A.v p).ne_zero ((map_ne_zero e).2 x0)) (pow_ne_zero _ ((X.A.v p).ne_zero (torus_section.adelic_gauge_prop.1 p))), map_mul, map_mul, map_pow, map_pow, mul_pow]
        ring_nf) (Real.log_le_log (mul_pos ((X.A.v p).pos ((map_ne_zero e).2 germ_at_zero)) (pow_pos (pos p) _)) (loc _ G g g' p))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, pr] at this
    rw [div_lt_iff₀ h_eps_r_pos] at hs
    have : (s : ℝ) ≤ (m * (s + 1) : ℕ) := Nat.cast_le.2 ((Nat.le_succ s).trans (Nat.le_mul_of_pos_left _ m0))
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  all_goals refine fn.coe_toFinset.ge (by_contra fun q => h ?_)
  all_goals simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt, not_not, map_inv₀] at q
  all_goals beta_reduce
  all_goals first
    | rw [(hγ _).2 fun i => (mem p _).1 (q.2 i), map_one, map_one, max_self, Real.log_one]
    | rw [q.1.2.2, Real.log_one]
    | rw [le_antisymm q.1.1.1 ((inv_le_one₀ ((X.A.v p).pos ((map_ne_zero _).2 x0))).1 q.1.1.2), Real.log_one]
end ideal_saturation_main_theorems.K
