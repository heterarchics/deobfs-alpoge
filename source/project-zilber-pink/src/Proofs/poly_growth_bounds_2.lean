import Proofs.lie_algebra_height_control
import Proofs.lie_algebra_approximation
import Proofs.psd_matrix_bounds
import Proofs.block_matrix_quadratic_form
import Proofs.kronecker_vec_trace_bound
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Kronecker
open approximation_growth_bounds (E growth_param_conditions Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def transcendental_witness (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ e : ℕ, Le j R e ∧ ∀ N, f N ≤ (N + 2) ^ e
section
variable {i j R : ℕ} {f h : ℕ → ℕ}
theorem transcendental_witness.mono (x : transcendental_witness i R f) (y : i ≤ j := by decide) : transcendental_witness j R f := x.imp fun _ x => ⟨x.1.mono y, x.2⟩
theorem transcendental_witness.const (R c : ℕ) (x : Le 2 R c := by first | exact approximation_growth_bounds.Le.le_of_le_R (by assumption) | (apply approximation_growth_bounds.Le.self_2; decide)) :
    transcendental_witness 2 R fun _ => c := ⟨c, x, fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩
theorem transcendental_witness.identity_is_polynomial_growth (R : ℕ) : transcendental_witness 0 R fun N => N := ⟨1, Le.rational_num_bound, fun N => by simp⟩
theorem transcendental_witness.mul : transcendental_witness i R f → transcendental_witness j R h → transcendental_witness (max i j + 1) R fun N => f N * h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b, (x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _)),
    fun N => pow_add (N + 2) a b ▸ Nat.mul_le_mul (ha N) (hb N)⟩
theorem transcendental_witness.add : transcendental_witness i R f → transcendental_witness j R h → transcendental_witness (max i j + 1 + 1) R fun N => f N + h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b + 1, ((x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _))).add Le.rational_num_bound, fun N => by
    have h1 := (ha N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [pow_succ]
    nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]⟩
theorem transcendental_witness.pow' {k : ℕ} : transcendental_witness i R f → Le j R k → transcendental_witness (max i j + 1) R fun N => f N ^ k := fun ⟨a, x, ha⟩ y =>
  ⟨a * k, (x.mono (le_max_left _ _)).mul (y.mono (le_max_right _ _)),
    fun N => pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (ha N) k⟩
theorem transcendental_witness.pow (k : ℕ) (x : transcendental_witness i R f) (y : k ≤ 65536 := by decide) : transcendental_witness (max i 0 + 1) R fun N => f N ^ k :=
  x.pow' (Le.self_2 y)
theorem transcendental_witness.comp : transcendental_witness i R f → transcendental_witness j R h → transcendental_witness (max (max j 2 + 1 + 1) i + 1) R fun N => f (h N) := fun ⟨_, x, ha⟩ hh =>
  ((hh.add (transcendental_witness.const R 2)).pow' x).imp fun _ hb => ⟨hb.1, fun N => (ha _).trans (hb.2 N)⟩
theorem transcendental_witness.val {N : ℕ} (x : transcendental_witness i R f) (y : Le i R N) : Le (i + 1 + 2) R (f N) :=
  let ⟨_, a, b⟩ := x; ((y.add Le.rational_num_bound).pow (a.mono (Nat.le_succ i))).Le_antitone (b N)
end
theorem poly_growth_bound_fintype_card (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : transcendental_witness 6 R (extract_witness_from_existential_bounded_field_degree_framework κ) :=
  ((transcendental_witness.const R _ (Le.le_factorial (j := 0) (Le.le_of_le_R h))).mul
    (((transcendental_witness.identity_is_polynomial_growth R).add (transcendental_witness.const R 1)).pow' (Le.le_of_le_R (j := 0) h))).mono
theorem poly_growth_bound_fintype_card_alt (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : transcendental_witness 7 R (bound_composed κ) :=
  ((poly_growth_bound_fintype_card R κ).comp ((transcendental_witness.const R (Fintype.card κ)).mul ((transcendental_witness.identity_is_polynomial_growth R).mul (transcendental_witness.identity_is_polynomial_growth R)))).mono
def local_chart_structure_nonvanishing_interpolation (g r R : ℕ) : Prop := Fintype.card (fin_g_coproduct g) ≤ R ∧ Fintype.card (fin_g_coproduct g × fin_g_coproduct g) ≤ R ∧ Fintype.card (fin_g_coproduct g × Fin r) ≤ R ∧
  Fintype.card (Fin r × Fin r) ≤ R ∧ Fintype.card (fin_g_coproduct (g + r)) ≤ R ∧ Fintype.card (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) ≤ R
theorem fintype_card_bound_from_params {R₀ R : ℕ} (hB : growth_param_conditions R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) (h : E 1 R₀ ≤ R) : local_chart_structure_nonvanishing_interpolation g r R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine le_trans (approximation_growth_bounds.le_one_of_le_enum hB ?_) h <;>
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;>
    repeat' first | exact Le.le_of_le_R hg | exact Le.le_of_le_R hr | apply Le.mul | apply Le.add

theorem submodule_matrix_rank_one {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    bounded_rational_submodule (⊤ : Submodule ℚ (Matrix m n ℚ)) 1 := fun A _ => by
  rw [matrix_eq_sum_single A]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (A i j) = A i j • single i j (1 : ℚ) by simp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, bounded_integer_lift_single i j⟩)
theorem submodule_matrix_rank_constructed (m1 : seminorm_axioms) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : bounded_rational_submodule q 1) (hs : bounded_rational_submodule s 1) :
    bounded_rational_submodule (block_submodule_construction (g := g) (r := r) m1 p q s) (1 + Fintype.card (fin_g_coproduct g) * (1 * 1)) := by
  rintro _ ⟨⟨c, a, v, S⟩, ⟨h1, h2, h3, -⟩, rfl⟩
  have ib : ∀ a v S, bounded_rational_matrix_lie_algebra_height_and_submodule 1 a → bounded_rational_matrix_lie_algebra_height_and_submodule 1 v → bounded_rational_matrix_lie_algebra_height_and_submodule 1 S → bounded_rational_matrix_lie_algebra_height_and_submodule (1 + Fintype.card (fin_g_coproduct g) * (1 * 1)) (tuple_to_linear_map ℚ m1 ((0 : ℚ), a, v, S) : matrix_over (g + r) ℚ) :=
    fun a v S x y z => by have := height_linear_combination_bound_bounded_integer_lifts_and_rational_submodules (k := 0) zero_le_one x y z; rwa [Nat.cast_zero] at this
  rw [show (c, a, v, S) = c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S) by simp, map_add, map_add, map_add,
    map_smul]
  let Z : Set (matrix_over (g + r) ℚ) := {A ∈ block_submodule_construction m1 p q s | bounded_rational_matrix_lie_algebra_height_and_submodule (1 + Fintype.card (fin_g_coproduct g) * (1 * 1)) A}
  refine add_mem (add_mem (add_mem ?_
    (push (s := Z) hq (tuple_to_linear_map ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, _, 0, 0),
      ⟨zero_mem _, m, zero_mem _, trivial⟩, rfl⟩, ib _ 0 0 ⟨B, b, rfl⟩ bounded_integer_lift_zero bounded_integer_lift_zero⟩) a h2))
    (push (s := Z) hs (tuple_to_linear_map ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, 0, _, 0),
      ⟨zero_mem _, zero_mem _, m, trivial⟩, rfl⟩, ib 0 _ 0 bounded_integer_lift_zero ⟨B, b, rfl⟩ bounded_integer_lift_zero⟩) v h3))
    (push (s := Z) submodule_matrix_rank_one (tuple_to_linear_map ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _) (fun B b _ =>
      ⟨⟨(0, 0, 0, _), ⟨zero_mem _, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ib 0 0 _ bounded_integer_lift_zero bounded_integer_lift_zero ⟨B, b, rfl⟩⟩) S trivial)
  rcases hp with rfl | rfl
  · rw [show c = 0 from h1, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, ⟨trivial, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ?_⟩)
    have := height_linear_combination_bound_bounded_integer_lifts_and_rational_submodules (g := g) (r := r) (k := 1) le_rfl bounded_integer_lift_zero bounded_integer_lift_zero bounded_integer_lift_zero
    rwa [Nat.cast_one] at this
theorem linear_map_low_action (c : ℚ) (a v S) (j : Fin r) : submodule_of_sub c a v S *ᵥ low ℚ g j = (-c) • low ℚ g j := by
  ext i
  obtain ⟨x | x | x, rfl⟩ := (g_inverse_lipschitz g r).surjective i <;>
    simp [show low ℚ g j = Pi.single (g_inverse_lipschitz g r (.inr (.inl j))) 1 from rfl, submodule_of_sub, fromBlocks_2, one_apply, Pi.single_apply]
  split_ifs <;> simp
theorem existence_of_bound_function_for_trivial_decomposition (m1 : seminorm_axioms) (R : ℕ) (hd : local_chart_structure_nonvanishing_interpolation g r R) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : bounded_rational_submodule q 1) (hs : bounded_rational_submodule s 1) :
    ∃ f, transcendental_witness 14 R f ∧ ∀ U N, bezout_coprime_data U N → bounded_rational_submodule (U ⊓ block_submodule_construction (g := g) (r := r) m1 p q s) (f N) := by
  obtain ⟨d1, -, -, -, -, derivation_six_is_zero⟩ := hd
  exact ⟨_, ((poly_growth_bound_fintype_card_alt R _ derivation_six_is_zero).comp ((transcendental_witness.identity_is_polynomial_growth R).add ((poly_growth_bound_fintype_card_alt R _ derivation_six_is_zero).comp ((transcendental_witness.const R 1).add
    ((transcendental_witness.const R (Fintype.card (fin_g_coproduct g))).mul (transcendental_witness.const R (1 * 1))))))).mono,
    fun _ _ hU => bounded_dual_implies_rational_submodule (hU.good_map_inter (rational_submodule_has_bounded_dual (submodule_matrix_rank_constructed m1 hp hq hs)))⟩
theorem existence_of_bound_function_for_submodule (m1 : seminorm_axioms) (R : ℕ) (hd : local_chart_structure_nonvanishing_interpolation g r R) {𝔭 : Submodule ℚ (matrix_over (g + r) ℚ)} (h : ∀ A, A ∈ 𝔭 ↔ is_block_upper_triangular A) :
    ∃ f, transcendental_witness 17 R f ∧ ∀ U N, bezout_coprime_data U N → bounded_rational_submodule (U ⊓ 𝔭) (f N) := by
  obtain ⟨f, pf, hf⟩ := existence_of_bound_function_for_trivial_decomposition m1 R hd (.inr rfl) submodule_matrix_rank_one submodule_matrix_rank_one
  have complex_sum_bounded_by := hd.2.2.2.2.1
  let Φ : matrix_over (g + r) ℚ →ₗ[ℚ] matrix_over (g + r) ℚ := LinearMap.mulRight ℚ (J (Fin (g + r)) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin (g + r)) ℚ)
  have e : bezout_coprime_data (LinearMap.ker Φ) (Fintype.card (fin_g_coproduct (g + r)) * (1 * 1) + Fintype.card (fin_g_coproduct (g + r)) * (1 * 1)) :=
    ⟨Set.range fun p : fin_g_coproduct (g + r) × fin_g_coproduct (g + r) => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ Φ, by
      rintro _ ⟨p, rfl⟩
      exact bounded_integer_lift_iff_entrywise.2 fun a b => bounded_integer_lift_iff_entrywise.1 (((bounded_integer_lift_single a b).transpose_2.mul base_case_zero_power).add (base_case_zero_power.mul (bounded_integer_lift_single a b))) p.1 p.2,
    fun x => ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
      fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩⟩
  have n := (transcendental_witness.const R (Fintype.card (fin_g_coproduct (g + r)))).mul (transcendental_witness.const R (1 * 1))
  refine ⟨_, (pf.comp ((transcendental_witness.identity_is_polynomial_growth R).add (n.add n))).mono, fun U N hU => ?_⟩
  have : 𝔭 = LinearMap.ker Φ ⊓ block_submodule_construction m1 ⊤ ⊤ ⊤ := Submodule.ext fun A => (h A).trans ⟨fun x => ⟨x.1, by
      obtain ⟨c, a, v, S, -, -, e⟩ := (iff_decomposition m1).1 x
      exact (mem_affine_group_iff_exists_triple m1).2 ⟨c, trivial, a, trivial, v, trivial, S, e.symm⟩⟩, fun x => ⟨x.1, by
      obtain ⟨c, -, a, -, v, -, S, rfl⟩ := (mem_affine_group_iff_exists_triple m1).1 x.2
      exact ⟨-c, linear_map_low_action c a v S⟩⟩⟩
  rw [this, ← inf_assoc]
  exact hf _ _ (hU.good_map_inter e)

theorem normalizer_bound_for_lie_subalgebra (n : Type) [Fintype n] [DecidableEq n] (R : ℕ) (d1 : Fintype.card n ≤ R)
    (d2 : Fintype.card (n × n) ≤ R) : ∃ f, transcendental_witness 9 R f ∧ ∀ (𝔪 : LieSubalgebra ℚ (Matrix n n ℚ)) N,
    bounded_rational_submodule 𝔪.toSubmodule N → bezout_coprime_data 𝔪.normalizer.toSubmodule (f N) := by
  refine ⟨_, transcendental_witness.mono ((transcendental_witness.const R (Fintype.card (n × n))).mul ((poly_growth_bound_fintype_card_alt R (n × n)).mul
    (((transcendental_witness.const R (Fintype.card n)).mul ((transcendental_witness.const R 1).mul (transcendental_witness.identity_is_polynomial_growth R))).add
      ((transcendental_witness.const R (Fintype.card n)).mul ((transcendental_witness.identity_is_polynomial_growth R).mul (transcendental_witness.const R 1)))))), fun 𝔪 N h => ?_⟩
  obtain ⟨Λ, h1, h2⟩ := rational_submodule_has_bounded_dual h
  refine ⟨{l' | ∃ l ∈ Λ, ∃ y ∈ 𝔪, bounded_rational_matrix_lie_algebra_height_and_submodule N y ∧ l' = l ∘ₗ (LinearMap.mulRight ℚ y - LinearMap.mulLeft ℚ y)}, ?_, fun x => ?_⟩
  · rintro _ ⟨l, hl, y, -, hy, rfl⟩
    exact bounded_integer_lift_iff_entrywise.2 fun i j => (h1 l hl).val (((bounded_integer_lift_single i j).mul hy).sub_2 (hy.mul (bounded_integer_lift_single i j)))
  · refine (𝔪.mem_normalizer_iff x).trans ⟨?_, fun hx y hy => ?_⟩
    · rintro hx _ ⟨l, hl, y, hy, -, rfl⟩
      exact (h2 _).1 (hx y hy) l hl
    · exact Submodule.span_le (p := 𝔪.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x)) |>.2
        (fun z hz => (h2 _).2 fun l hl => hx _ ⟨l, hl, z, hz.1, hz.2, rfl⟩) (h hy)
theorem rational_approximation_bound_bounded_integer_lifts_and_rational_submodules (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) (R₀ R : ℕ) (hB : growth_param_conditions R₀) (d0 : Fintype.card (m × n) ≤ R₀) (d1 : (c ^ 2)⁻¹ ≤ R₀) (hR : approximation_growth_bounds.E 5 R₀ ≤ R) :
    ∃ f, transcendental_witness 11 R f ∧ ∀ (Q : Matrix m m ℝ) χ (Q' : Matrix n n ℝ) χ' (E : Matrix m m ℤ) (E' : Matrix n n ℤ)
      (U : Submodule ℚ (Matrix m n ℚ)) (𝒢 : Set (Matrix m n ℤ)) (X : ℕ), p_adic_condition c Q χ → p_adic_condition c Q' χ' →
      (∀ x ∈ 𝒢, conditional_vector_map ℚ x ∈ U) → U ≤ Submodule.span ℚ (conditional_vector_map ℚ '' 𝒢) → (∀ x ∈ 𝒢, ∀ y ∈ 𝒢, |((E * x * E')ᵀ * y).trace| ≤ X) →
      (∀ x ∈ U, ∃ z ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U, Q * map_to_real_x x * Q' = conditional_vector_map ℝ E * z * conditional_vector_map ℝ E') → bounded_rational_submodule U (f X) := by
  obtain ⟨C, d2, hC⟩ := matrix_entry_bound_instance_matrix_quadratic_form_bounds (m × n) (c ^ 2) (by positivity) R₀ hB d0 d1
  have d3 : ⌈C⌉₊ ≤ R := (Nat.ceil_le.2 d2).trans hR
  have D4_vec_mul_injective : Fintype.card (m × n) ≤ R := (approximation_growth_bounds.le_R_implies_le_E 5 d0).trans hR
  obtain ⟨c', -, hc'⟩ := s1 (m × n) (c ^ 2) (by positivity)
  refine ⟨_, transcendental_witness.mono ((transcendental_witness.const R ⌈C⌉₊).mul ((((poly_growth_bound_fintype_card R (m × n)).pow 2).mul (transcendental_witness.const R (Fintype.card (m × n)))).add (transcendental_witness.const R 1))),
    fun Q χ Q' χ' E E' U 𝒢 X w w' g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result => ?_⟩
  have hw := ((cancellation_mod_three m n c Q χ hc w).2 Q' χ' w').1
  have hp := (hc' _ _ hw).1
  have hu := hp.det_pos.ne'.isUnit
  obtain ⟨H, D, h1, h2, h3, h4, h5, -, h7⟩ := proj (fun x : 𝒢 => matrix_linear_equiv_pi ℤ x.1) _ (E ⊗ₖ E'ᵀ) X hp (fun x => by
      obtain ⟨z, hz, e⟩ := analytic_zeta_polynomial_dependence_result _ (g1 x.1 x.2)
      refine ⟨matrix_linear_equiv_pi ℝ z, scalar_extend_span ℝ g2 ((Submodule.span ℝ _).comap (matrix_linear_equiv_pi ℝ).toLinearMap) ?_ hz, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [determinant_rat_cast_compat]
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · rw [map_to_real_x, determinant_rat_cast_compat] at e
        rw [← w'.1.eq, show int_matrix_to_real_matrix_quadratic_form_bounds (E ⊗ₖ E'ᵀ) = conditional_vector_map ℝ E ⊗ₖ (conditional_vector_map ℝ E')ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _,
          vec_kronecker_mul_transpose_identity, ← e]
        exact vec_kronecker_mul_transpose_identity Q Q' (conditional_vector_map ℝ x.1))
    fun x y => by rw [vec_kronecker_mul_transpose_identity, transpose_kronecker_product]; exact eta2_over_eta3_cubed _ x.2 _ y.2
  have z_sub_x_ne_zero := hC _ _ ((extract_witness_from_existential_bounded_field_degree_framework (m × n) X ^ 2 * Fintype.card (m × n) + 1 : ℕ) : ℝ) {H} hw (by positivity) (by
      rintro _ rfl
      rw [h5, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, int_matrix_to_real_matrix_quadratic_form_bounds, ← determinant_mul_bounded_integer_lifts_and_rational_submodules]
      refine (AddMonoidHom.map_trace (Int.castAddHom ℝ) _).symm.trans_le ?_
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
        (Nat.cast_nonneg (α := ℤ) (Fintype.card (m × n)))
      rw [Int.coe_castAddHom]
      beta_reduce
      exact_mod_cast (h7.trans this).trans (le_add_of_nonneg_right zero_le_one)) H rfl (by
      rw [Matrix.mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ hu]
      exact Submodule.subset_span ⟨H, rfl, rfl⟩)
  refine g2.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have h_sub_ne_zero : (D : ℚ) • conditional_vector_map ℚ x = ∑ k, (x k.1 k.2 : ℚ) • conditional_vector_map ℚ ((matrix_linear_equiv_pi ℤ).symm (Hᵀ k)) := by
    ext i j
    have : ∑ k, H (i, j) k * x k.1 k.2 = D * x i j := congrFun (h3 ⟨x, hx⟩) (i, j)
    rw [Matrix.sum_apply]
    show (D : ℚ) * (x i j : ℤ) = ∑ k, (x k.1 k.2 : ℚ) * (H (i, j) k : ℤ)
    simp only [mul_comm (H _ _)] at this
    exact_mod_cast this.symm
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h_sub_ne_zero]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨integer_span_preserves_membership (fun y : 𝒢 => g1 y.1 y.2) (h4 k), _, fun i j => ?_, rfl⟩)
  have := (z_sub_x_ne_zero (i, j) k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  show |H (i, j) k| ≤ _
  exact_mod_cast this
theorem multi_bound_for_lie_algebra_constructions (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (le_H_plus_one_times_pi : gram_matrix_determinant) (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (stabilizer_axioms : stabilizer_classification_axioms)
    (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : growth_param_conditions R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) : ∃ f, transcendental_witness 29 R f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : multiplicative_submultiplicative g) b s N, s.IsSymm →
      compatible_data (six_zero_instance (omega_is_good γ.1) b s) 𝔨 𝔪 → bounded_rational_submodule 𝔪.toSubmodule N → compatible_tau_lie 𝔨 T → hermite_reduction_conditions c (delta_i T) → central_element g r ∈ 𝔨.normalizer →
      bounded_rational_submodule (zeta_eval_pair 𝔨).toSubmodule (f N) ∧ bounded_rational_submodule (poly_q_is 𝔨) (f N) ∧ bounded_rational_submodule (p_ne_two_jet_integral_uniqueness 𝔨) (f N) := by
  have hd : local_chart_structure_nonvanishing_interpolation g r R := fintype_card_bound_from_params hB hg hr₀ ((approximation_growth_bounds.E_mono_left (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, D4_vec_mul_injective, complex_sum_bounded_by, derivation_six_is_zero⟩ := id hd
  obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, -⟩ : local_chart_structure_nonvanishing_interpolation g r (E 2 R₀) := fintype_card_bound_from_params hB hg hr₀ (approximation_growth_bounds.E_mono_left (by decide) _)
  obtain ⟨c1, u4, hc1, h4⟩ := transform_inverse_bound_unconditional g c hc R₀ hB hg hc'
  obtain ⟨c2, h_snd_bound, norm_inv_two_complex_le_one, h1⟩ := posdef_inverse_bound_matrix_quadratic_form_bounds_2 (fin_g_coproduct g) c1 hc1 _ (hB.E 2) u1 u4
  rw [approximation_growth_bounds.E_add_cancel] at h_snd_bound
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  have h_inv_pow6_lower : (min (min c1 c2) 1)⁻¹ ≤ E 3 R₀ := by
    rcases min_choice (min c1 c2) 1 with e | e <;> rw [e]
    · rcases min_choice c1 c2 with e | e <;> rw [e]
      exacts [approximation_growth_bounds.le_E_up_real u4, h_snd_bound]
    · rw [_root_.inv_one]; exact_mod_cast le_trans (by decide) (hB.E 3)
  have h_u_pow_7_le_one : (min (min c1 c2) 1 ^ 2)⁻¹ ≤ E 4 R₀ := by
    rw [← inv_pow]; exact approximation_growth_bounds.ninety_nine_le_E_succ hB (approximation_growth_bounds.abs_le_iterated_F.pow (approximation_growth_bounds.abs_le_iterated_F.le_of_le_R (by positivity) h_inv_pow6_lower) Le.rational_num_bound)
  have h_pi_vanish : E 5 (E 4 R₀) ≤ R := (approximation_growth_bounds.E_add_cancel 5 4 R₀).trans_le hR
  obtain ⟨height_zero_real, proj_onto_set, hr0⟩ := rational_approximation_bound_bounded_integer_lifts_and_rational_submodules s1 cancellation_mod_three (fin_g_coproduct g) (fin_g_coproduct g) hc3 _ R (hB.E 4) (approximation_growth_bounds.up double_submodule_via_product) h_u_pow_7_le_one h_pi_vanish
  obtain ⟨r1, projection_recovery, hr1⟩ := rational_approximation_bound_bounded_integer_lifts_and_rational_submodules s1 cancellation_mod_three (fin_g_coproduct g) (Fin r) hc3 _ R (hB.E 4) (approximation_growth_bounds.up triple_product_of_t_minus_one_is_zero) h_u_pow_7_le_one h_pi_vanish
  obtain ⟨f_i_nonzero, schmidt_subspace_bound_quadratic_form_packing_bounds, rational_in_zmultiples_implies_zero⟩ := existence_of_bound_function_for_trivial_decomposition m1 R hd (.inl rfl) submodule_matrix_rank_one submodule_matrix_rank_one
  obtain ⟨f1, eval_composition_with_selector, hf1⟩ := existence_of_bound_function_for_trivial_decomposition m1 R hd (q := ⊥) (.inl rfl) bot_le submodule_matrix_rank_one
  obtain ⟨f2, pf2, hf2⟩ := existence_of_bound_function_for_trivial_decomposition m1 R hd (q := ⊥) (s := ⊥) (.inl rfl) bot_le bot_le
  have kappa_injective := schmidt_subspace_bound_quadratic_form_packing_bounds.comp (poly_growth_bound_fintype_card_alt R (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)))
  have matrix_right_inverse := eval_composition_with_selector.comp (poly_growth_bound_fintype_card_alt R (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)))
  have n0 := transcendental_witness.const R (Fintype.card (fin_g_coproduct g))
  refine ⟨_, transcendental_witness.mono (((proj_onto_set.comp ((transcendental_witness.const R (Fintype.card (fin_g_coproduct g × fin_g_coproduct g))).mul
      ((n0.mul ((n0.mul ((transcendental_witness.const R 1).mul kappa_injective)).mul (transcendental_witness.const R 1))).mul kappa_injective))).add
    (projection_recovery.comp ((transcendental_witness.const R (Fintype.card (fin_g_coproduct g × Fin r))).mul ((n0.mul ((transcendental_witness.const R 1).mul matrix_right_inverse)).mul matrix_right_inverse)))).add
    (pf2.comp (poly_growth_bound_fintype_card_alt R (fin_g_coproduct (g + r) × fin_g_coproduct (g + r))))), fun 𝔨 𝔪 T γ b s N hs matrix_conjugate hm hN hr hw => ?_⟩
  have hγ := ((choice_q_H_pi_bound g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := stabilizer_axioms g r T hN.1
  obtain ⟨t1, -, -, opaque_implication_3⟩ := a3 𝔨 hp hw
  obtain ⟨n1, shift_two, -⟩ := (a2 _ _ _ t1).2.1 (opaque_implication_3 hN).1
  have w_is_grade_zero := (h4 _ hr).1
  have w_of_EE_identity := (cancellation_mod_three _ Unit c1 _ _ hc1 w_is_grade_zero).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have w_of_WEx_identity := (cancellation_mod_three _ Unit c2 _ _ norm_inv_two_complex_le_one (h1 _ _ w_is_grade_zero).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have W_cubed_zero := (cancellation_mod_three (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := rational_submodule_has_bounded_dual hm
  have i_two_ge_one : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have delta_x_expansion_sum := SymplecticGroup.mem_iff'.1 γ.2
  have delta_eq_difference := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : conditional_vector_map ℚ γ⁻¹.1 = (omega_is_good γ.1)⁻¹ := (norm_inv_unit γ).symm
  refine ⟨bound_matrix_monotone (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | conditional_vector_map ℚ z ∈ zeta_eval_pair 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ f_i_nonzero (bound_composed (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) N)} _
      w_of_EE_identity w_of_WEx_identity (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    bound_matrix_monotone (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | conditional_vector_map ℚ z ∈ poly_q_is 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (bound_composed (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) N)} _
      w_of_EE_identity W_cubed_zero (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), bound_matrix_monotone (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (matrix_conjugate _).1 ((diagonal_component_membership m1 hp).1 hx)
    rw [conjugation_transform_law double_poly_map hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (rational_in_zmultiples_implies_zero _ _ e) (mulRightLinearMap _ ℚ (omega_is_good γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (omega_is_good γ.1)⁻¹ ∘ₗ coefficient_with_base ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_affine_group_iff_exists_triple m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (omega_is_good γ.1)⁻¹ * coefficient_with_base ℚ _ * omega_is_good γ.1
      rw [top_left_block_of_block_matrix, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (mem_affine_group_iff_exists_triple m1).1 hB'.2
      obtain ⟨v', S', bound_iterated, -⟩ := conjugate_sandwich_eq_id m1 double_poly_map hγ b hs hp matrix_conjugate (e1.symm ▸ hB'.1 :)
      have e2 : conditional_vector_map ℚ (γ⁻¹.1 * coefficient_with_base ℤ B * γ.1) = (omega_is_good γ.1)⁻¹ * coefficient_with_base ℚ (conditional_vector_map ℚ B) * omega_is_good γ.1 := by
        rw [determinant_mul_bounded_integer_lifts_and_rational_submodules, determinant_mul_bounded_integer_lifts_and_rational_submodules, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, top_left_block_of_block_matrix]
        exact (diagonal_component_membership m1 hp).2 (adjusted_value m1 hp hw bound_iterated).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, i_two_ge_one, Matrix.mul_one, ← Matrix.mul_assoc, i_two_ge_one, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) delta_x_expansion_sum delta_eq_difference]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact trace_transpose_product_bound (matrix_product_entry_bound_bounded_integer_lifts_and_rational_submodules (matrix_product_entry_bound_bounded_integer_lifts_and_rational_submodules J_matrix_entry_bound hx.2) J_matrix_entry_bound) hy.2
  · refine ⟨_, (le_H_plus_one_times_pi g _ _ n1).1 _ (scalar_mult_mem_closure hx), ?_⟩
    have e1 : (neg_j_times_tau (delta_i T))⁻¹ = -(cast_to_complex (delta_i T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [neg_j_times_tau, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (cast_to_complex _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, neg_j_times_tau, integral_span_base_change]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (matrix_conjugate _).1 ((vector_component_membership m1).1 hx)
    rw [conjugation_formula_zero_a double_poly_map hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (omega_is_good γ.1)⁻¹ ∘ₗ modular_pair_from_lifted_values ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_affine_group_iff_exists_triple m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, top_right_block_of_block_matrix, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (mem_affine_group_iff_exists_triple m1).1 hB'.2
      obtain ⟨v', S', bound_iterated, -, k_leq_R_bound⟩ := conjugate_sandwich_eq_id m1 double_poly_map hγ b hs hp matrix_conjugate (e1.symm ▸ hB'.1 :)
      have e2 : conditional_vector_map ℚ (γ⁻¹.1 * modular_pair_from_lifted_values ℤ B) = (omega_is_good γ.1)⁻¹ * modular_pair_from_lifted_values ℚ (conditional_vector_map ℚ B) := by rw [determinant_mul_bounded_integer_lifts_and_rational_submodules, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, top_right_block_of_block_matrix, ← (k_leq_R_bound rfl rfl).1]
        exact (adjusted_value m1 hp hw bound_iterated).2.1
      · rw [← Matrix.mul_assoc, i_two_ge_one, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, delta_x_expansion_sum]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact trace_transpose_product_bound (matrix_product_entry_bound_bounded_integer_lifts_and_rational_submodules J_matrix_entry_bound hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (shift_two x hx).1, ?_⟩
    rw [neg_j_times_tau, integral_span_base_change, conditional_vector_map, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (matrix_conjugate _).1 ((symmetric_component_membership m1).1 hx)
    rw [conjugation_formula_zero_a double_poly_map hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, bracket_right_zero, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (bottom_right_block_of_block_matrix 0 0 0 x).symm (push (hf2 _ _ e) (right_block_submatrix ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_affine_group_iff_exists_triple m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (mem_affine_group_iff_exists_triple m1).1 hB'.2
    obtain ⟨v', S', bound_iterated, -, k_leq_R_bound⟩ := conjugate_sandwich_eq_id m1 double_poly_map hγ b hs hp matrix_conjugate (e1.symm ▸ hB'.1 :)
    refine ⟨?_, right_block_submatrix ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, bottom_right_block_of_block_matrix, ← (k_leq_R_bound rfl rfl).2 rfl]
    exact (adjusted_value m1 hp hw bound_iterated).2.2
theorem existence_of_integer_element_in_lie_algebra (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (g r : ℕ)
    (R : ℕ) (hd : local_chart_structure_nonvanishing_interpolation g r R) : ∃ f, transcendental_witness 19 R f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : multiplicative_submultiplicative (g + r)) N, fixes_low_vectors γ → compatible_data (omega_is_good γ.1) 𝔥 𝔪 → bounded_rational_submodule 𝔪.toSubmodule N → good_sequence_properties 𝔥 T →
      ∃ (z : ℤ) (v : is_product_function g r ℤ) (S : neighborhood_structure r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ submodule_of_sub (z : ℚ) 0 (conditional_vector_map ℚ v) (conditional_vector_map ℚ S) ∈ 𝔥 := by
  obtain ⟨d1, d2, d3, D4_vec_mul_injective, complex_sum_bounded_by, derivation_six_is_zero⟩ := id hd
  obtain ⟨f, pf, hf⟩ := existence_of_bound_function_for_trivial_decomposition m1 R hd (q := ⊥) (.inr rfl) bot_le submodule_matrix_rank_one
  refine ⟨_, transcendental_witness.mono ((pf.comp (poly_growth_bound_fintype_card_alt R (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)))).add (transcendental_witness.const R 1)), fun 𝔥 𝔪 T γ N hγ matrix_conjugate hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(tuple_eq_iff _ 0 _ 0 (conditional_vector_map ℚ 0) 0 (conditional_vector_map ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (int_matrix_to_ring_linear_map ℚ).map_zero, (int_matrix_to_ring_linear_map ℚ).map_zero⟩, mk_zero_x m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := decompose_symplectic_element_decomposition double_poly_map hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := stabilizer_axioms g r T hA.1
  have q_bracket_bound := block_matrix_property double_poly_map (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := lie_correspondence_total (positive_definite_implies_invertible_det q_bracket_bound) 𝔥
  obtain ⟨v, S, h3, -⟩ := conjugate_sandwich_eq_id m1 double_poly_map (one_mem _) v₀ h1 hA.2.1 c1 (((transfer_integral_closure g r).2.2 _ ((galois_division_valuation g r T hA.1).2.2.2 _ q_bracket_bound).1).2.1 𝔨
    ((((galois_analytic_div g r _ q_bracket_bound).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, matrix_conjugate, e, conjugation_formula_zero_a double_poly_map h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (rational_submodule_has_bounded_dual hm)) (entryLinearMap ℚ ℚ (g_inverse_lipschitz g r (.inr (.inr ⟨0, hr⟩))) (g_inverse_lipschitz g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (mem_affine_group_iff_exists_triple m1).1 hB'.2
      obtain ⟨v, S, bound_iterated, k_leq_R_bound, -⟩ := conjugate_sandwich_eq_id m1 double_poly_map h0 b hs hA.2.1 (e ▸ matrix_conjugate) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at bound_iterated k_leq_R_bound
      rw [← e, e1, norm_inv_unit, omega_is_good, omega_is_good, ← determinant_mul_bounded_integer_lifts_and_rational_submodules, ← determinant_mul_bounded_integer_lifts_and_rational_submodules] at k_leq_R_bound
      have t1 := (diagonal_entry_of_block_matrix t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, modular_pair_from_lifted_values ℤ (γ⁻¹.1 * B * γ.1), right_block_submatrix ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (top_right_block_of_block_matrix t 0 v S).symm.trans (congrArg (modular_pair_from_lifted_values ℚ) k_leq_R_bound), (bottom_right_block_of_block_matrix t 0 v S).symm.trans (congrArg (right_block_submatrix ℚ) k_leq_R_bound)] at bound_iterated
      exact bound_iterated) _ ⟨h3, (mem_affine_group_iff_exists_triple m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((diagonal_entry_of_block_matrix _ _ _ _ _).symm.trans h4)
def lie_algebra_span_property (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔩 : Lie (g + r)) T N, bounded_element_condition c T → compatible_tau_lie 𝔩 T → spectral_gap_data 𝔩 N →
  ∃ (q : ℕ) (v₀ : is_product_function g r ℤ) (s₀ : neighborhood_structure r ℤ) (coset_elem : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    compatible_data (six_zero_instance 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) coset_elem 𝔩 ∧ central_element g r ∈ coset_elem.normalizer ∧
    (good_sequence_properties 𝔩 T → central_element g r ∈ coset_elem) ∧ bounded_rational_submodule (zeta_eval_pair coset_elem).toSubmodule ((N + 2) ^ e) ∧ bounded_rational_submodule (poly_q_is coset_elem) ((N + 2) ^ e) ∧
    bounded_rational_submodule (p_ne_two_jet_integral_uniqueness coset_elem) ((N + 2) ^ e)
theorem existence_of_exponent_for_approximation_property (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (le_H_plus_one_times_pi : gram_matrix_determinant) (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms)
    (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : growth_param_conditions R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) :
    ∃ e, Le 55 R e ∧ lie_algebra_span_property g r c e := by
  have hd : local_chart_structure_nonvanishing_interpolation g r R := fintype_card_bound_from_params hB hg hr₀ ((approximation_growth_bounds.E_mono_left (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, D4_vec_mul_injective, complex_sum_bounded_by, derivation_six_is_zero⟩ := id hd
  obtain ⟨partial_sum_mul_element, pp, hp⟩ := multi_bound_for_lie_algebra_constructions l1 choice_q_H_pi_bound le_H_plus_one_times_pi s1 cancellation_mod_three m1 double_poly_map stabilizer_axioms g r hc R₀ hB hg hr₀ hc' R hR
  obtain ⟨f1, eval_composition_with_selector, hf1⟩ := existence_of_integer_element_in_lie_algebra m1 double_poly_map galois_division_valuation transfer_integral_closure galois_analytic_div stabilizer_axioms g r R hd
  obtain ⟨𝔭, hp1, hp2⟩ := (transfer_integral_closure g r).2.1
  obtain ⟨fn, sum_of_coefficients, hn⟩ := normalizer_bound_for_lie_subalgebra (fin_g_coproduct (g + r)) R complex_sum_bounded_by derivation_six_is_zero
  obtain ⟨proper_subgroup_existence, pi, hi⟩ := existence_of_bound_function_for_submodule m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  have P0 := (transcendental_witness.identity_is_polynomial_growth R).add (pi.comp sum_of_coefficients)
  have poly_q := (transcendental_witness.const R (Fintype.card (fin_g_coproduct g × Fin r))).mul ((poly_growth_bound_fintype_card_alt R (fin_g_coproduct g × Fin r)).comp (pp.comp P0))
  have lie_adjoint_and_bilinear_forms := (transcendental_witness.const R (Fintype.card (Fin r × Fin r))).mul ((poly_growth_bound_fintype_card_alt R (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := transcendental_witness.const R (Fintype.card (fin_g_coproduct g))
  obtain ⟨e, coroot_commutes_with_other_e, he⟩ := (((transcendental_witness.const R 2).mul ((eval_composition_with_selector.comp P0).pow 2)).mul ((((transcendental_witness.const R 1).add poly_q).add lie_adjoint_and_bilinear_forms).add
    (n0.mul (n0.mul (((transcendental_witness.const R 1).add poly_q).mul poly_q))))).add pp
  refine ⟨e, coroot_commutes_with_other_e.mono (by decide), fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, matrix_conjugate, hm⟩ := lie_decomposition_existence choice_q_H_pi_bound hS
  have h_ne := ((double_poly_map g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := decompose_symplectic_element_decomposition double_poly_map hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → compatible_data (six_zero_instance 1 b s) 𝔨 𝔥 → compatible_data (omega_is_good γ.1) 𝔥 𝔫 → bounded_rational_submodule 𝔫.toSubmodule M →
      compatible_tau_lie 𝔥 T → central_element g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((bracket_is_symmetric b₀ (omega_is_good γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := lie_correspondence_transitive c1 c2
      rwa [eγ, (((double_poly_map g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((symm_transform_preserves_properties double_poly_map galois_analytic_div hs c1 hT.1).1 h2)
      ((hensel_lemma_holds choice_q_H_pi_bound m1 ad_J_is_idempotent_cubed hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ : ∃ 𝔥 𝔫, compatible_data (omega_is_good γ.1) 𝔥 𝔫 ∧ bounded_rational_submodule 𝔫.toSubmodule (N + proper_subgroup_existence (fn N)) ∧ good_sequence_properties 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (good_sequence_properties 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : good_sequence_properties 𝔩 T
    · exact ⟨𝔩, 𝔪, matrix_conjugate, bound_matrix_monotone hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q, -⟩ := (transfer_integral_closure g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (normalizer_interaction (positive_definite_implies_invertible_det h_ne) matrix_conjugate A) ?_,
      bound_matrix_monotone (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((a_le_t_minus_invR_times_J_with_Q 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, abs_le_one_cases⟩ := lie_correspondence_total (positive_definite_implies_invertible_det h_ne) 𝔭
    obtain ⟨h_finite_sub, main_result_step_three⟩ := exists_equivariant_conjugate (positive_definite_implies_invertible_det h_ne) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((galois_analytic_div g r _ h_ne).2.2.2 _ _ abs_le_one_cases).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((abs_le_one_cases A).1 h)),
      fun h => (hp1 _).2 (((((galois_analytic_div g r _ (galois_analytic_div g r _ h_ne).1).2.2.2 _ _ (divisibility_symmetry (positive_definite_implies_invertible_det h_ne) main_result_step_three)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((main_result_step_three A).2 h))⟩
  obtain ⟨z, v, S, z0, integer_matrix_one, total_scale⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have power_p_minus_one_in_closure : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • conditional_vector_map ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, twisted_eval_hom⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • conditional_vector_map ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := twisted_eval_hom ▸ ((exists_decomposition_symm m1 (g2.2.1 _ total_scale)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := exists_equivariant_conjugate (positive_definite_implies_invertible_det (block_matrix_property double_poly_map (one_mem _) v0 hs0)) 𝔥
  have w_of_EE_identity : central_element g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ total_scale
    rw [tuple_smul _ _ _ _ _ m1, inv_mul_cancel₀ power_p_minus_one_in_closure, smul_zero] at this
    rwa [c1, conjugation_of_generator double_poly_map v0 hs0, ev, twisted_eval_hom, smul_inv_smul₀ two_ne_zero]
  have A1 := (symm_transform_preserves_properties double_poly_map galois_analytic_div hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := stabilizer_axioms g r _ A1.1
  obtain ⟨t1, -, sum_bounded_by_next_growth, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer w_of_EE_identity)
  obtain ⟨-, u1, double_submodule_via_product⟩ := (a2 _ _ _ t1).1.1 (sum_bounded_by_next_growth w_of_EE_identity ▸ A1 :)
  obtain ⟨-, root_property_holds, R_valuation_height_diophantine_approximation⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((transfer_integral_closure g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer w_of_EE_identity)
  rw [(hensel_lemma_holds choice_q_H_pi_bound m1 ad_J_is_idempotent_cubed hT.1 _ hs0.neg).2.1] at u1
  rw [(hensel_lemma_holds choice_q_H_pi_bound m1 ad_J_is_idempotent_cubed hT.1 _ hs0.neg).2.2] at double_submodule_via_product
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := quantize_step root_property_holds u1
  obtain ⟨d, finset_product_norm_ratio⟩ : ∃ d, abs_ev T = q_to_real_matrix_map v0 + q_to_real_matrix_map (conditional_vector_map ℚ b) + d := ⟨abs_ev T - _, (add_sub_cancel _ _).symm⟩
  have d1 : abs_ev T + map_to_real_x (-v0) - q_to_real_matrix_map (conditional_vector_map ℚ b) = d := by rw [finset_product_norm_ratio, rat_matrix_to_real_map_equality, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((abs_ev T + map_to_real_x (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (k_leq_R_bound i j)
  have d3 : (at_5 T).map re - (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (v0 + conditional_vector_map ℚ b)) d - map_to_real_x (s0 + (2 : ℚ)⁻¹ • make_tuple v0 (conditional_vector_map ℚ b)) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (p_ne_two_jet_integral_uniqueness 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (complex_scalar_real_part_in_span double_submodule_via_product 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (pair_op_preserves_span_extension t1.2.2.2 _ (scalar_mult_mem_closure bound_iterated) d (d1 ▸ Submodule.sub_mem _ u1 (scalar_mult_mem_closure bound_iterated)))))
    rw [one_smul, show ∀ y : neighborhood_structure r ℝ, (at_5 T + real_cast_bound_at_level y).map re = (at_5 T).map re + y from fun _ => rfl, finset_product_norm_ratio]
    simp only [rat_matrix_to_real_map_equality, map_add, map_neg, map_smul_is_smul, rational_cast_commutes, Rat.cast_inv, Rat.cast_ofNat]
    simp only [bilinear_map_equality, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, bracket_self_zero_bounded_integer_lifts_and_rational_submodules]
    module
  obtain ⟨l, matrix_right_inverse, matrix_left_inverse⟩ := quantize_step R_valuation_height_diophantine_approximation d3
  obtain ⟨v1, eval_fst_map⟩ : ∃ v1, v1 = v0 + conditional_vector_map ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, shifted_gaussian_approximation_result_pade_approximation_main⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • make_tuple v0 (conditional_vector_map ℚ b) + conditional_vector_map ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := shifted_gaussian_approximation_result_pade_approximation_main ▸ (hs0.add ((bracket_is_symmetric _ _ m1).smul _)).add (t1.2.1 _ matrix_right_inverse)
  have w_of_WEx_identity : six_zero_instance 1 v1 s1 * central_element g r * (six_zero_instance 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (element_in_set_under_condition m1 w_of_EE_identity bound_iterated (Submodule.smul_mem _ (2 : ℚ) matrix_right_inverse))
    rw [conjugation_formula_zero_a double_poly_map (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [conjugation_of_generator double_poly_map v1 hs1, eval_fst_map, shifted_gaussian_approximation_result_pade_approximation_main]
    convert this using 2 <;> module
  have q_bracket_bound : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, inv_apply_2⟩ : ∃ V, int_matrix_to_ring_linear_map ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, q_bracket_bound, eval_fst_map, ev]
    show _ • conditional_vector_map ℚ v + _ • conditional_vector_map ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, int_matrix_to_ring_linear_map ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, commutator_symplectic_form_identity, q_bracket_bound, shifted_gaussian_approximation_result_pade_approximation_main, twisted_eval_hom, ev, bilinear_map_equality (_ • _), map_smul,
      LinearMap.smul_apply, ← bilinear_map_equality]
    show _ • conditional_vector_map ℚ S + _ + _ • conditional_vector_map ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (fin_g_coproduct g × Fin r) * bound_composed (fin_g_coproduct g × Fin r) (partial_sum_mul_element (N + proper_subgroup_existence (fn N))) = good_point_struct at he d2
  generalize Fintype.card (Fin r × Fin r) * bound_composed (Fin r × Fin r) (partial_sum_mul_element (N + proper_subgroup_existence (fn N))) = M2 at he matrix_left_inverse
  have x1 : ∀ i j, |map_to_real_x v1 i j| ≤ 1 + good_point_struct := fun i j => by
    have : map_to_real_x v1 i j = abs_ev T i j - d i j := by rw [finset_product_norm_ratio, eval_fst_map, rat_matrix_to_real_map_equality, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have c0_prime_bound : ∀ i j, |map_to_real_x s1 i j| ≤ (1 + good_point_struct + M2 + Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * ((1 + good_point_struct) * good_point_struct)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (matrix_left_inverse i j)
    have h2 := abs_le.1 (commutator_entry_bound x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : map_to_real_x s1 i j = map_to_real_x (s0 + (2 : ℚ)⁻¹ • make_tuple v0 (conditional_vector_map ℚ b)) i j + l i j := by rw [shifted_gaussian_approximation_result_pade_approximation_main]; simp [map_to_real_x]
    simp only [← eval_fst_map, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [good_point_struct.cast_nonneg (α := ℝ)]
  have y0_in_domain_X : ∀ Y ≤ 1 + good_point_struct + M2 + Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * ((1 + good_point_struct) * good_point_struct)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left integer_matrix_one 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := positive_definite_implies_invertible_det (block_matrix_property double_poly_map (one_mem _) v1 hs1)
  obtain ⟨coset_elem, abs_le_one_cases⟩ := exists_equivariant_conjugate hu 𝔩
  have W_cubed_zero := (normalizer_interaction hu abs_le_one_cases _).2 (eta2_over_eta3_cubed w_of_WEx_identity)
  obtain ⟨one_le_y_x, y2, h_zero_set_cover⟩ := par coset_elem 𝔩 𝔪 v1 s1 N hs1 abs_le_one_cases matrix_conjugate hm hN W_cubed_zero
  have def_delta_weighted_term := (Nat.le_add_left _ _).trans he
  have pm_identity := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 pm_identity inv_apply_2 is y0_in_domain_X
  have witt_trunc_lift : (int_matrix_to_ring_linear_map ℚ W)ᵀ = int_matrix_to_ring_linear_map ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, coset_elem, q0, (mul_one q).ge.trans (y0_in_domain_X 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun witt_trunc_lift i) j),
    fun i j => (bounded_ratio_by_degree_k (Y := 1 + good_point_struct) inv_apply_2 (by exact_mod_cast x1) i j).trans (by exact_mod_cast y0_in_domain_X _ (by omega)),
    fun i j => (bounded_ratio_by_degree_k is c0_prime_bound i j).trans (by exact_mod_cast y0_in_domain_X _ le_rfl), ?_, W_cubed_zero, fun h => (abs_le_one_cases _).2 (analytic_zeta_polynomial_dependence_result h w_of_WEx_identity),
    bound_matrix_monotone one_le_y_x def_delta_weighted_term, bound_matrix_monotone y2 def_delta_weighted_term, bound_matrix_monotone h_zero_set_cover def_delta_weighted_term⟩
  rw [← inv_smul_smul₀ pm_identity v1, ← inv_smul_smul₀ pm_identity s1, ← inv_apply_2, ← is] at abs_le_one_cases
  exact abs_le_one_cases
theorem bound_for_lie_algebra_from_rational_data (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (g r R : ℕ) (d1 : Fintype.card (fin_g_coproduct g) ≤ R) : ∃ f, transcendental_witness 22 R f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : is_product_function g r ℚ)
    (W : neighborhood_structure r ℚ), principal_element_conditions 𝔥 B L → 0 < q → q ≤ X → bounded_rational_matrix_lie_algebra_height_and_submodule X V → bounded_rational_matrix_lie_algebra_height_and_submodule X W → W.IsSymm →
      compatible_data (six_zero_instance 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → bounded_rational_submodule 𝔥.toSubmodule X → bounded_rational_submodule B X → bounded_rational_submodule L X →
      bounded_rational_submodule 𝔨.toSubmodule (f X) := by
  have n0 := transcendental_witness.const R (Fintype.card (fin_g_coproduct g))
  have inv_gamma_mul_eq_one := (transcendental_witness.identity_is_polynomial_growth R).mul (transcendental_witness.identity_is_polynomial_growth R)
  have iterate_three_eq_compose := (transcendental_witness.const R 2).mul (transcendental_witness.identity_is_polynomial_growth R)
  have iterate_four_eq_compose := fun {j f} (h : transcendental_witness j R f) => (transcendental_witness.const R 2).mul ((n0.pow 2).mul ((transcendental_witness.identity_is_polynomial_growth R).mul h))
  have P := (((((iterate_three_eq_compose.mul (transcendental_witness.identity_is_polynomial_growth R)).mul (transcendental_witness.identity_is_polynomial_growth R)).add (iterate_three_eq_compose.mul (n0.mul inv_gamma_mul_eq_one))).add (iterate_three_eq_compose.mul (iterate_four_eq_compose (transcendental_witness.identity_is_polynomial_growth R)))).add (iterate_four_eq_compose (n0.mul inv_gamma_mul_eq_one))).add
    (iterate_three_eq_compose.mul iterate_three_eq_compose)
  refine ⟨_, (P.add (n0.mul (P.mul (transcendental_witness.const R 1)))).mono, fun ε 𝔥 B L 𝔨 q X V W t q0 q_bracket_bound hV hW hs matrix_conjugate s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := positive_definite_implies_invertible_det (block_matrix_property double_poly_map (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have pm_identity := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have span_of_bilinear_pair : 1 ≤ X := q0.trans_le q_bracket_bound
  beta_reduce
  generalize one_point_weighted_sum_probabilistic_independence_bounds : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | bounded_rational_matrix_lie_algebra_height_and_submodule (Z + Fintype.card (fin_g_coproduct g) * (Z * 1)) A}
  let Φ := intersection_of_conjugated_subalgebras (six_zero_instance 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ tuple_to_linear_map ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, bounded_rational_matrix_lie_algebra_height_and_submodule X a → bounded_rational_matrix_lie_algebra_height_and_submodule X v → bounded_rational_matrix_lie_algebra_height_and_submodule X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v boolean_component_weight S hS ia inv_apply_2 is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((matrix_conjugate _).1 ((hm _).2 ⟨k, hε, a, ha, v, boolean_component_weight, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = submodule_of_sub ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • make_tuple V v - make_tuple V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (conjugation_transform_law double_poly_map (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [tuple_smul _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, bilinear_map_equality, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have bound_iterated : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have k_leq_R_bound : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have card_le_two_pow_T : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have block_matrix_assembly : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have le_two_pow_T : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) block_matrix_assembly
    have bounded_integrality_implies_subring := bounded_rational_matrix_lie_algebra_height_and_submodule.mul (m := fin_g_coproduct g) ia hV
    rw [e]
    exact height_linear_combination_bound_bounded_integer_lifts_and_rational_submodules (by omega) ((ia.smul _).mono (by omega))
      (((((inv_apply_2.smul _).mono bound_iterated).sub_2 ((bounded_integrality_implies_subring.smul _).mono (card_le_two_pow_T _))).add ((hV.smul _).mono le_two_pow_T)).mono (by omega))
      ((((((is.smul _).mono bound_iterated).add (((height_product_bound_bounded_integer_lifts_and_rational_submodules hV inv_apply_2).smul _).mono (card_le_two_pow_T _))).sub_2 (height_product_bound_bounded_integer_lifts_and_rational_submodules hV bounded_integrality_implies_subring)).add
        ((hW.smul _).mono block_matrix_assembly)).mono (by omega))
  rw [← conjugation_involutive_bounded_integer_lifts_and_rational_submodules hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, boolean_component_weight, S, hS, e⟩ := (hm _).1 ((matrix_conjugate _).2 hA)
  have kappa_injective := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem bounded_integer_lift_zero bounded_integer_lift_zero bounded_integer_lift_zero)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => kappa_injective _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ bounded_integer_lift_zero bounded_integer_lift_zero) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => kappa_injective 0 𝔥.zero_mem _ h2 0 L.zero_mem bounded_integer_lift_zero ⟨Z, h1, rfl⟩ bounded_integer_lift_zero) v boolean_component_weight)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => kappa_injective 0 𝔥.zero_mem 0 B.zero_mem _ h2 bounded_integer_lift_zero bounded_integer_lift_zero ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this
theorem existence_of_maximal_subalgebra_with_bound (choice_q_H_pi_bound : symplectic_action_axiom) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (galois_division_valuation : complex_conjugation_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) (g r : ℕ) {c : ℝ} (R : ℕ)
    (d1 : Fintype.card (fin_g_coproduct g) ≤ R) (ms : ∃ e, Le 55 R e ∧ lie_algebra_span_property g r c e) :
    ∃ f, transcendental_witness 58 R f ∧ ∀ (𝔩 : Lie (g + r)) T N, bounded_element_condition c T → spectral_gap_data 𝔩 N → compatible_tau_lie 𝔩 T → (good_sequence_properties 𝔩 T → bounded_rational_submodule 𝔩.toSubmodule (f N)) ∧
      ∃ coset_elem : Lie (g + r), bounded_rational_submodule coset_elem.toSubmodule (f N) ∧ coset_elem ≤ 𝔩 ∧ compatible_tau_lie coset_elem T ∧ shifted_set coset_elem T = shifted_set 𝔩 T ∧
        ∀ 𝔲, pair_well_formed g 𝔲 ≤ 𝔩 → pair_well_formed g 𝔲 ≤ coset_elem := by
  obtain ⟨e, coroot_commutes_with_other_e, he⟩ := ms
  obtain ⟨f, pf, hf⟩ := bound_for_lie_algebra_from_rational_data m1 double_poly_map g r R d1
  refine ⟨_, (pf.comp ⟨e, coroot_commutes_with_other_e, fun _ => le_rfl⟩).mono, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, q_bracket_bound, hs, boolean_component_weight, hs', matrix_conjugate, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have of_symm_c := block_matrix_property double_poly_map (one_mem _) ((q : ℚ)⁻¹ • conditional_vector_map ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := positive_definite_implies_invertible_det of_symm_c
  obtain ⟨pq', main_result_final, -, reduction_coordinate_height_dichotomy⟩ := galois_analytic_div g r _ of_symm_c
  have n1 := (((galois_analytic_div g r _ pq').2.2.2 _ _ (divisibility_symmetry hu matrix_conjugate)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := stabilizer_axioms g r _ n1.1
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨shift_two, w_of_EE_identity, -⟩ := opaque_implication_3 n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 q_bracket_bound ⟨v, by exact_mod_cast boolean_component_weight, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨coset_elem, c2⟩ := lie_correspondence_total hu (mk false (zeta_eval_pair 𝔨) (poly_q_is 𝔨) (p_ne_two_jet_integral_uniqueness 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have w_of_WEx_identity := ((a3 _ shift_two.2.1 (element_in_normalizer_bounded_integer_lifts_and_rational_submodules m1 t1 false)).2.2.2 shift_two).2.1
  rw [e0, e1, e2, ← w_of_EE_identity] at w_of_WEx_identity
  have bound_iterated := (reduction_coordinate_height_dichotomy _ _ c2).2.2 _ n1.1
  have k_leq_R_bound := ((reduction_coordinate_height_dichotomy _ _ matrix_conjugate).2.2 _ n1.1).2.2.1
  rw [mobius_transform_inv_is_identity choice_q_H_pi_bound galois_division_valuation galois_analytic_div of_symm_c hT.1] at bound_iterated k_leq_R_bound
  refine ⟨fun h => key true 𝔩 (sum_bounded_by_next_growth (hA h) ▸ matrix_conjugate :), coset_elem, key false coset_elem c2, (lie_correspondence_preserves_order hu c2 matrix_conjugate).1 t2, bound_iterated.1 shift_two,
    by rw [← bound_iterated.2.2.1, w_of_WEx_identity, k_leq_R_bound], fun 𝔲 h => (lie_correspondence_preserves_order hu (main_result_final 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (symmetric_component_membership m1).2 ((lie_correspondence_preserves_order hu (main_result_final 𝔲) matrix_conjugate).2 h hA), rfl⟩
theorem lie_algebra_integral_approximation_main (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (le_H_plus_one_times_pi : gram_matrix_determinant) (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms)
    (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) : lie_algebra_integral_approximation := fun g r _ hc R₀ hB hg hr hc' =>
  (existence_of_exponent_for_approximation_property l1 choice_q_H_pi_bound le_H_plus_one_times_pi s1 cancellation_mod_three m1 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation transfer_integral_closure galois_analytic_div stabilizer_axioms g r hc R₀ hB hg hr hc' _ le_rfl).imp fun _ h => ⟨approximation_growth_bounds.approximate_function hB h.1.mono, h.2⟩
theorem lie_algebra_dual_basis_bound_main (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (le_H_plus_one_times_pi : gram_matrix_determinant) (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms)
    (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (stabilizer_axioms : stabilizer_classification_axioms) : lie_algebra_dual_basis_bound := by
  intro g r c hc R₀ hB hg hr hc'
  have hd : local_chart_structure_nonvanishing_interpolation g r (E 9 R₀) := fintype_card_bound_from_params hB hg hr (approximation_growth_bounds.E_mono_left (by decide) _)
  obtain ⟨f, pf, hf⟩ := existence_of_maximal_subalgebra_with_bound choice_q_H_pi_bound m1 double_poly_map galois_division_valuation galois_analytic_div stabilizer_axioms g r _ hd.1
    (existence_of_exponent_for_approximation_property l1 choice_q_H_pi_bound le_H_plus_one_times_pi s1 cancellation_mod_three m1 double_poly_map ad_J_is_idempotent_cubed galois_division_valuation transfer_integral_closure galois_analytic_div stabilizer_axioms g r hc R₀ hB hg hr hc' _ le_rfl)
  obtain ⟨e, coroot_commutes_with_other_e, he⟩ := (poly_growth_bound_fintype_card_alt _ (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) hd.2.2.2.2.2).comp pf
  refine ⟨e, approximation_growth_bounds.approximate_function hB (coroot_commutes_with_other_e.mono (by decide)), fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := dual_rep ((hf 𝔥 T N hT hS (((transfer_integral_closure g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (bound_composed (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : matrix_over (g + r) ℤ, toC (omega_is_good B) = conditional_vector_map ℂ B := determinant_rat_cast_compat ℂ
  have matrix_right_inverse : Submodule.span ℂ (Set.range fun k => conditional_vector_map ℂ (h k)) ≤ cons_bit 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have matrix_left_inverse : ∀ Y, (∀ k, matrix_linear_equiv_pi ℂ (conditional_vector_map ℂ (l k)) ⬝ᵥ matrix_linear_equiv_pi ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => conditional_vector_map ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => matrix_left_inverse Y ((h4 ℂ Y).1 hY)) matrix_right_inverse, fun Y => ⟨fun hY k => (transpose_kronecker_product _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => matrix_right_inverse (matrix_left_inverse Y fun k => (transpose_kronecker_product _ _).trans (hY k))⟩⟩
end theta_series_lie_algebra.pade_approximation_main
