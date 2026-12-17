import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Data.Int.Star
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Proofs.integer_submodule_span
import Proofs.effective_degree_bounds
import Proofs.quadratic_form_bounds
import Proofs.lattice_embedding_norm

section

open multivariate_polynomial_homogeneous.algebraic_height_bounds_2
namespace quadratic_form_bounds

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] {A : σ → Matrix κ κ ℤ} {adj : σ → σ} {t ρ : ℕ}
  {P Q : Matrix κ κ ℝ}

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem fiber_card_injection_exists (hP : P.PosDef) : ∃ L : (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ,
    Function.Injective L ∧ ∀ v, ‖L v‖ = √(gen_element_of_index_schanuel_main_existence P v) := by
  obtain ⟨U, hU, hS⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hP.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
  refine ⟨(WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap ∘ₗ U.mulVecLin,
    (WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.injective.comp (mulVec_injective_iff_isUnit.2 hU),
      fun v => ?_⟩
  rw [EuclideanSpace.norm_eq, gen_element_of_index_schanuel_main_existence, hS, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

omit [DecidableEq κ] in
private theorem linear_map_matrix_action (L : (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ) (a : κ →
    ℝ) (x : Matrix κ κ ℤ) :
    L (a ᵥ* x.map (↑)) = ∑ i, a i • L ((↑) ∘ x i) := by
  rw [vecMul_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul L _ _

private theorem sqrt_le_nat_bound {y : ℝ} (h : y ≤ ρ) : √y ≤ (ρ + 1 : ℕ) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans ?_⟩
  have : (0 : ℝ) ≤ ρ := by positivity
  push_cast
  nlinarith

private theorem int_matrix_nonsingular_is_unit {x : Matrix κ κ ℤ} (hx : x.det ≠ 0) : IsUnit (x.map ((↑) : ℤ → ℝ)) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Int.cast_det]
  exact_mod_cast hx

private theorem quadratic_form_matrix_vector_bound (ht : Fintype.card κ ≤ t) (hP : P.PosDef) {x : Matrix κ κ ℤ}
    (h : ∀ i, gen_element_of_index_schanuel_main_existence P ((↑) ∘ x i) ≤ ρ) {a : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, |a i| ≤ c) :
    gen_element_of_index_schanuel_main_existence P (a ᵥ* x.map (↑)) ≤ t * t * ρ * c ^ 2 := by
  obtain ⟨L, -, hL⟩ := fiber_card_injection_exists hP
  refine ((Real.sqrt_le_left (y := t * √ρ * c) (by positivity)).1 ?_).trans_eq
    (by rw [mul_pow, mul_pow, Real.sq_sqrt ρ.cast_nonneg, sq])
  rw [← hL, linear_map_matrix_action]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (c * √ρ) fun i _ => ?_).trans ?_)
  · rw [norm_smul, hL]
    exact mul_le_mul (ha i) (Real.sqrt_le_sqrt (h i)) (Real.sqrt_nonneg _) hc
  · have : (Fintype.card κ : ℝ) ≤ t := by exact_mod_cast ht
    rw [nsmul_eq_mul, Finset.card_univ, mul_assoc, mul_comm c]
    gcongr

private theorem coefficient_bound_quadratic_form_bounds_2 (ht : Fintype.card κ ≤ t) (hQ : Q.PosDef)
    (sep : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ gen_element_of_index_schanuel_main_existence Q ((↑) ∘ m)) {x : Matrix κ κ ℤ} (hx : x.det ≠ 0)
    (k : ∀ i, gen_element_of_index_schanuel_main_existence Q ((↑) ∘ x i) ≤ ρ) (a : κ → ℝ) (i : κ) :
    |a i| ≤ (2 * (2 * t * (ρ + 1) + 1) ^ t : ℕ) * √(gen_element_of_index_schanuel_main_existence Q (a ᵥ* x.map (↑))) := by
  obtain ⟨L, inj, hL⟩ := fiber_card_injection_exists hQ
  let ι : (κ → ℤ) →+ EuclideanSpace ℝ κ := AddMonoidHom.mk' (fun m => L ((↑) ∘ m)) fun m m' => by
    rw [← map_add]
    congr 1
    ext j
    simp
  have hs : lattice_embedding_norm_bounds.good_frame_structure_lattice_embedding_norm_bounds ι x (ρ + 1) :=
    { independent :=
      (linearIndependent_rows_iff_isUnit.2 (int_matrix_nonsingular_is_unit hx)).map' L (LinearMap.ker_eq_bot.2 inj)
      y_bound_implies_integral := fun m => by
        obtain ⟨b, hb⟩ := vecMul_surjective_iff_isUnit.2 (int_matrix_nonsingular_is_unit hx) ((↑) ∘ m)
        refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨b, ?_⟩
        exact (linear_map_matrix_action L b x).symm.trans (congrArg L hb)
      short := fun j => (hL _).trans_le (sqrt_le_nat_bound (k j)) }
  have := hs.bounded_by_card_product (K := (2 * t * (ρ + 1) + 1) ^ t) (fun m hm =>
    (Real.one_le_sqrt.2 (sep m hm)).trans_eq (hL _).symm)
    ((Nat.pow_le_pow_left (by gcongr) _).trans (Nat.pow_le_pow_right (by omega) ht)) a i
  rw [← hL, linear_map_matrix_action, Nat.cast_mul]
  exact this

private theorem bounded_basis_existence {D : ℕ} (hD : D ≠ 0) (M : Submodule ℤ (κ → ℤ))
    (h : ∀ i, Pi.single i (D : ℤ) ∈ M) :
    ∃ b : Matrix κ κ ℤ, (∀ i j, (b i j).natAbs ≤ D) ∧ (∀ i, b i ∈ M) ∧ ∀ y ∈ M, ∃ c,
      c ᵥ* b = y := by
  let e := Fintype.equivFin κ
  let φ := LinearEquiv.funCongrLeft ℤ ℤ e
  obtain ⟨b, hb, sp⟩ := integer_submodule_bounded_span _ D hD (M.comap φ.toLinearMap) fun i => by
    convert h (e.symm i) using 1
    refine Iff.of_eq (congrArg (· ∈ M) (funext fun j => ?_))
    simp [φ, Pi.single_apply, Equiv.eq_symm_apply]
  refine ⟨of fun i => φ (b (e i)), fun i j => hb _ _, fun i => ?_, fun y hy => ?_⟩
  · exact (sp ▸ Submodule.subset_span ⟨e i, rfl⟩ : b (e i) ∈ M.comap φ.toLinearMap)
  · have : φ.symm y ∈ Submodule.span ℤ (Set.range b) := by
      rw [sp]
      simpa using hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 this
    refine ⟨c ∘ e, ?_⟩
    rw [← φ.apply_symm_apply y, ← hc, map_sum, vecMul_eq_sum, ← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (map_smul φ _ _).symm

theorem main_approximation_result_quadratic_form_bounds_2_3 (ht : Fintype.card κ ≤ t) (hP : P.PosDef) (hQ : Q.PosDef)
    (sep : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ gen_element_of_index_schanuel_main_existence Q ((↑) ∘ m)) {x : Matrix κ κ ℤ} (hx : x.det ≠ 0)
    (h : ∀ i, gen_element_of_index_schanuel_main_existence P ((↑) ∘ x i) ≤ ρ) (k : ∀ i, gen_element_of_index_schanuel_main_existence Q ((↑) ∘ x i) ≤ ρ) :
      equiv_structure (rho_t_bound t ρ) P Q := by
  intro v
  obtain ⟨a, rfl⟩ := vecMul_surjective_iff_isUnit.2 (int_matrix_nonsingular_is_unit hx) v
  have h0 : 0 ≤ gen_element_of_index_schanuel_main_existence Q (a ᵥ* x.map (↑)) := by
    simpa [gen_element_of_index_schanuel_main_existence] using hQ.posSemidef.dotProduct_mulVec_nonneg (a ᵥ* x.map (↑))
  refine (quadratic_form_matrix_vector_bound ht hP h (by positivity) (coefficient_bound_quadratic_form_bounds_2 ht hQ sep hx k a)).trans ?_
  rw [mul_pow, Real.sq_sqrt h0, ← mul_assoc, rho_t_bound]
  refine mul_le_mul_of_nonneg_right ?_ h0
  norm_cast
  rw [mul_pow (t * _), mul_pow t, sq t]
  gcongr
  nlinarith

theorem unimodular_matrix_existence (ht : Fintype.card κ ≤ t) (hP : P.PosDef) (h : section_data ρ P) :
    ∃ g : Matrix κ κ ℤ, IsUnit g ∧ ∀ i, gen_element_of_index_schanuel_main_existence P ((↑) ∘ gᵀ i) ≤ (t * t * ρ : ℕ) := by
  obtain ⟨x, hx, h⟩ := h
  let M : Submodule ℤ (κ → ℤ) :=
    (LinearMap.range (LinearMap.lsmul ℤ (κ → ℤ) x.det)).comap x.vecMulLinear
  have mem (y) : y ∈ M ↔ ∃ z : κ → ℤ, x.det • z = y ᵥ* x := by simp [M]
  obtain ⟨b, hb, measurable_bounded_implies_integrable_measurable_bounded_integra, sp⟩ := bounded_basis_existence (Int.natAbs_ne_zero.2 hx) M fun i => by
    refine (mem _).2 ⟨x.det.sign • x i, ?_⟩
    rw [single_vecMul, smul_smul, Int.mul_sign_self]
    rfl
  choose G hG using fun i => (mem _).1 (measurable_bounded_implies_integrable_measurable_bounded_integra i)
  have hR : (x.det : ℝ) ≠ 0 := by exact_mod_cast hx
  refine ⟨(of G)ᵀ, (isUnit_transpose _).2 (vecMul_surjective_iff_isUnit.1 fun z => ?_), fun i => ?_⟩
  · obtain ⟨c, hc⟩ := sp (z ᵥ* x.adjugate) ((mem _).2 ⟨z, by simp [adjugate_mul]⟩)
    refine ⟨c, smul_right_injective _ hx ?_⟩
    have e : x.det • of G = b * x := by
      ext i j
      exact congrFun (hG i) j
    simp only [← vecMul_smul, e, ← vecMul_vecMul, hc]
    simp [adjugate_mul]
  · have e : ((↑) ∘ (of G)ᵀᵀ i : κ → ℝ) = (fun j => (b i j : ℝ) / x.det) ᵥ* x.map (↑) := by
      ext j
      have := congrArg ((↑) : ℤ → ℝ) (congrFun (hG i) j)
      simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, Int.cast_mul, Int.cast_sum] at this
      simp only [vecMul, dotProduct, map_apply, div_mul_eq_mul_div, ← Finset.sum_div, ← this]
      simp [hR]
    rw [e]
    refine (quadratic_form_matrix_vector_bound ht hP h one_pos.le fun j => ?_).trans_eq (by push_cast; ring)
    rw [abs_div, div_le_one (abs_pos.2 hR)]
    have := hb i j
    zify at this
    exact_mod_cast this

theorem integer_solution_bound (ht : Fintype.card κ ≤ t) (hP : P.PosDef)
    (sep : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ gen_element_of_index_schanuel_main_existence P ((↑) ∘ m)) {g : Matrix κ κ ℤ} {z : κ →
      ℤ} (hg : g.det ≠ 0)
    (h : ∀ i, gen_element_of_index_schanuel_main_existence P ((↑) ∘ gᵀ i) ≤ ρ) (hz : gen_element_of_index_schanuel_main_existence P ((↑) ∘ (g *ᵥ z)) ≤ ρ) (i : κ) :
    (z i).natAbs ≤ rho_t_bound t ρ := by
  have h1 := coefficient_bound_quadratic_form_bounds_2 ht hP sep (x := gᵀ) (by rwa [det_transpose]) h ((↑) ∘ z) i
  have e : ((↑) ∘ z) ᵥ* gᵀ.map ((↑) : ℤ → ℝ) = (↑) ∘ (g *ᵥ z) := by
    ext j
    simp [vecMul, mulVec, dotProduct, mul_comm]
  rw [e] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (sqrt_le_nat_bound hz) (by positivity))
  rw [Function.comp_apply, ← Int.cast_abs, ← Nat.cast_natAbs] at h2
  have t0 : 0 < t := (Fintype.card_pos_iff.2 ⟨i⟩).trans_le ht
  refine le_trans (by exact_mod_cast h2) (le_trans ?_ (Nat.le_self_pow two_ne_zero _))
  rw [mul_assoc t, mul_comm (ρ + 1)]
  exact Nat.le_mul_of_pos_left _ t0

end quadratic_form_bounds

end

namespace quadratic_form_bounds

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] {A : σ → Matrix κ κ ℤ} {adj : σ → σ} {t ρ : ℕ}
  {P Q : Matrix κ κ ℝ}

open RealInnerProductSpace MatrixOrder Module lattice_embedding_norm_bounds

section
variable {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
  {T : σ → M → M} {B : σ → V →ₗ[ℝ] V}

private structure norm_preserving_commuting_map (B : σ → V →ₗ[ℝ] V) (S : V →ₗ[ℝ] V) : Prop where
  ne_zero : ∀ v ≠ 0, S v ≠ 0
  norm_le : ∀ v, ‖S v‖ ≤ ‖v‖
  comm : ∀ a v, S (B a v) = B a (S v)

private theorem separating_map_extension (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u,
    B a' v⟫) {ι : M →+ V}
    (hι : separating_polynomial_degree_bound ι) {r ρ : ℕ} {x : Fin r → M} (hx : ∀ k, ‖ι (x k)‖ ≤ ρ) {W : Submodule ℝ V}
    (hW : W = Submodule.span ℝ (Set.range fun k => ι (x k))) (upper_range_set_is_closed : ∀ a, ∀ v ∈ W, B a v ∈ W)
    (out : ∃ m, ι m ∉ W) : ∃ (S : V →ₗ[ℝ] V) (y : M), norm_preserving_commuting_map B S ∧ (∀ m ≠ 0, 1 ≤ ‖S (ι m)‖) ∧
      (∀ k, S (ι (x k)) = ι (x k)) ∧ S (ι y) ∉ W ∧ ‖S (ι y)‖ ≤ r * ρ + 2 := by
  classical
  have ex : ∃ n : ℕ, ∃ y, ι y ∉ W ∧ ‖scaled_star_projection W ((1 / 2) ^ n) (ι y)‖ ≤ r * ρ + 2 := by
    obtain ⟨y, hy, hn⟩ := exists_short_element_outside_span hx hW out
    have h0 : 0 < ‖ι y - W.starProjection (ι y)‖ + 1 := by positivity
    obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, y, hy, (norm_add_le _ _).trans (add_le_add hn ?_)⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [← one_div, lt_div_iff₀ h0] at h
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  obtain ⟨y, hy, hn⟩ := Nat.find_spec ex
  have hs : (0 : ℝ) < (1 / 2) ^ Nat.find ex := by positivity
  have hs' : ((1 / 2) ^ Nat.find ex : ℝ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let p : V →ₗ[ℝ] V := W.starProjection
  let S : V →ₗ[ℝ] V := p + ((1 / 2) ^ Nat.find ex : ℝ) • (LinearMap.id - p)
  have hS : ∀ v, S v = scaled_star_projection W ((1 / 2) ^ Nat.find ex) v := fun _ => rfl
  refine ⟨S, y, ⟨fun v boolean_component_weight h => boolean_component_weight ?_, fun v => ?_, fun a v => scaled_star_projection_commutes_with_operator adjoint upper_range_set_is_closed _ a v⟩,
    fun m hm => ?_,
    fun k => scaled_star_projection_fixes_submodule _ (hW ▸ Submodule.subset_span ⟨k, rfl⟩), fun h =>
      hy (scaled_star_projection_preimage hs.ne' h), hn⟩
  · rw [hS] at h
    rwa [scaled_star_projection_fixes_submodule _ (scaled_star_projection_preimage hs.ne' (h ▸ W.zero_mem))] at h
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have e := scaled_star_projection_norm_squared W 1 v
    rw [scaled_star_projection_one_is_identity] at e
    rw [hS, scaled_star_projection_norm_squared, e]
    gcongr
  · rw [hS]
    by_cases threshold_bound : ι m ∈ W
    · rw [scaled_star_projection_fixes_submodule _ threshold_bound]
      exact hι m hm
    rcases hk : Nat.find ex with _ | k
    · rw [pow_zero, scaled_star_projection_one_is_identity]
      exact hι m hm
    · have h1 := Nat.find_min ex (m := k) (by omega)
      have h2 : r * ρ + 2 < ‖scaled_star_projection W ((1 / 2) ^ k) (ι m)‖ := lt_of_not_ge fun h => h1 ⟨m, threshold_bound, h⟩
      have h3 := scaled_star_projection_norm_bound W ((1 / 2) ^ k) (ι m)
      have h4 : (0 : ℝ) ≤ r * ρ := by positivity
      rw [pow_succ]
      linarith

private theorem separating_map_bounded_norm (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u, B a' v⟫)
    (bound : ∀ a v, ‖B a v‖ ≤ t * ‖v‖) {ι : M →+ V} (hT : ∀ a m,
      ι (T a m) = B a (ι m)) (hι : separating_polynomial_degree_bound ι) {r : ℕ}
    (hr : r ≤ t) (hρ : 1 ≤ ρ) {x : Fin r → M} (hx : ∀ k, ‖ι (x k)‖ ≤ ρ)
    (out : ∃ m, ι m ∉ Submodule.span ℝ (Set.range fun k => ι (x k))) :
    ∃ (S : V →ₗ[ℝ] V) (y : M), norm_preserving_commuting_map B S ∧ (∀ m ≠ 0, 1 ≤ ‖S (ι m)‖) ∧
      (∀ k, S (ι (x k)) = ι (x k)) ∧
      S (ι y) ∉ Submodule.span ℝ (Set.range fun k => ι (x k)) ∧ ‖S (ι y)‖ ≤ (t + 2) * ρ := by
  have hr' : (r : ℝ) ≤ t := by exact_mod_cast hr
  have h_one_le_rho : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  by_cases h : ∀ a k, B a (ι (x k)) ∈ Submodule.span ℝ (Set.range fun k => ι (x k))
  · obtain ⟨S, y, h1, h2, h3, h4, h5⟩ := separating_map_extension adjoint hι hx rfl
      (fun a v boolean_component_weight => Submodule.mem_comap.1 (Submodule.span_le.2
        (Set.range_subset_iff.2 fun k => Submodule.mem_comap.2 (h a k)) boolean_component_weight)) out
    exact ⟨S, y, h1, h2, h3, h4, h5.trans (by nlinarith)⟩
  · push Not at h
    obtain ⟨a, k, hk⟩ := h
    refine ⟨.id, T a (x k), ⟨fun _ h => h, fun _ => le_rfl, fun _ _ => rfl⟩, hι, fun _ => rfl,
      hT a _ ▸ hk, ?_⟩
    rw [hT]
    refine (bound a _).trans ((mul_le_mul_of_nonneg_left (hx k) (Nat.cast_nonneg t)).trans ?_)
    nlinarith

private theorem separating_map_with_independent_set (adjoint : ∀ a, ∃ a', ∀ u v, ⟪B a u, v⟫ = ⟪u,
    B a' v⟫) (ht : finrank ℝ V ≤ t)
    (bound : ∀ a v, ‖B a v‖ ≤ t * ‖v‖) {ι : M →+ V} (hT : ∀ a m,
      ι (T a m) = B a (ι m)) (hι : separating_polynomial_degree_bound ι) :
    ∃ (S : V →ₗ[ℝ] V) (r : ℕ) (x : Fin r → M), norm_preserving_commuting_map B S ∧ (∀ m ≠ 0, 1 ≤ ‖S (ι m)‖) ∧
      good_frame_structure_lattice_embedding_norm_bounds (S.toAddMonoidHom.comp ι) x ((t + 2) ^ t) := by
  by_contra H
  have key : ∀ r ≤ t + 1, ∃ (S : V →ₗ[ℝ] V) (x : Fin r → M), norm_preserving_commuting_map B S ∧
    (∀ m ≠ 0, 1 ≤ ‖S (ι m)‖) ∧
      (LinearIndependent ℝ fun k => S (ι (x k))) ∧ ∀ k, ‖S (ι (x k))‖ ≤ ((t + 2) ^ r : ℕ) := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨.id, Fin.elim0, ⟨fun _ h => h, fun _ => le_rfl, fun _ _ => rfl⟩, hι,
        linearIndependent_empty_type, fun k => k.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨S, x, h1, h2, h3, h4⟩ := ih (by omega)
      have out : ∃ m, S (ι m) ∉ Submodule.span ℝ (Set.range fun k => S (ι (x k))) := by
        by_contra h
        push Not at h
        exact H ⟨S, r, x, h1, h2, h3, h, fun k => (h4 k).trans
          (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega)))⟩
      obtain ⟨S', y, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, pair_five_eq_inv⟩ :=
        separating_map_bounded_norm (ι := S.toAddMonoidHom.comp ι) (T := T) adjoint bound
        (fun a m => (congrArg S (hT a m)).trans (h1.comm a _)) h2 (by
          omega) (Nat.one_le_pow _ _ (by omega)) h4 out
      have e : (fun k => (S' ∘ₗ S) (ι ((Fin.cons y x : Fin (r + 1) → M) k))) =
          Fin.cons (S' (S (ι y))) fun k => S (ι (x k)) := by
        funext k
        refine Fin.cases rfl (fun k => unit_shift_lemma k) k
      refine ⟨S' ∘ₗ S, Fin.cons y x, ⟨fun v boolean_component_weight => ceiling_quotient_formula.ne_zero _ (h1.ne_zero v boolean_component_weight),
        fun v => (ceiling_quotient_formula.norm_le _).trans (h1.norm_le v), fun a v =>
          (congrArg S' (h1.comm a v)).trans (ceiling_quotient_formula.comm a _)⟩, degree_formula_local_embedding_approximation,
        e ▸ linearIndependent_finCons.2 ⟨h3, pair_four_eq_neg_2⟩, fun k => ?_⟩
      refine Fin.cases (pair_five_eq_inv.trans_eq (by push_cast; ring)) (fun k => ?_) k
      exact (congrArg norm (unit_shift_lemma k)).trans_le
        ((h4 k).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) (by omega))))
  obtain ⟨S, x, -, -, h, -⟩ := key (t + 1) le_rfl
  have := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

end

private theorem posdef_factorization (h : P.PosDef) :
    ∃ L : (κ → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ κ, ∀ x y, ⟪L x, L y⟫ = x ⬝ᵥ P *ᵥ y := by
  obtain ⟨U, hU, hS⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
  refine ⟨(toLinearEquiv' U hU.invertible).trans (WithLp.linearEquiv 2 ℝ _).symm, fun x y => ?_⟩
  rw [hS, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rfl

private theorem exists_nonsingular_sigma {r : ℕ} {x : Fin r → κ → ℤ} (hx : LinearIndependent ℝ fun k =>
    ((↑) ∘ x k : κ → ℝ))
    (span : ∀ m : κ → ℤ, ((↑) ∘ m : κ → ℝ) ∈ Submodule.span ℝ (Set.range fun k =>
      ((↑) ∘ x k : κ → ℝ))) :
    ∃ e : κ → Fin r, (of fun i => x (e i)).det ≠ 0 := by
  have top : Submodule.span ℝ (Set.range fun k => ((↑) ∘ x k : κ → ℝ)) = ⊤ := by
    refine top_unique ((Pi.basisFun ℝ κ).span_eq ▸ Submodule.span_le.2
      (Set.range_subset_iff.2 fun i => ?_))
    have e : Pi.basisFun ℝ κ i = (↑) ∘ (Pi.single i 1 : κ → ℤ) :=
      funext fun j => by simp [Pi.single_apply]
    exact e ▸ span _
  have card := finrank_span_eq_card hx
  rw [top, finrank_top, finrank_fintype_fun_eq_card] at card
  let e := Fintype.equivOfCardEq card
  have unit : IsUnit ((of fun i => x (e i)).map (↑) : Matrix κ κ ℝ) :=
    linearIndependent_rows_iff_isUnit.1 (hx.comp e e.injective)
  refine ⟨e, fun h => ((isUnit_iff_isUnit_det _).1 unit).ne_zero ?_⟩
  rw [← Int.cast_det, h, Int.cast_zero]

theorem pos_def_separated_adjoint_bounded.exists_refined_positive_definite (h : pos_def_separated_adjoint_bounded A adj t P) (ht : Fintype.card κ ≤ t) :
    ∃ Q, pos_def_separated_adjoint_bounded A adj t Q ∧ section_data (t_bound_exponent t) Q ∧ equiv_structure 1 Q P := by
  obtain ⟨L, hL⟩ := posdef_factorization h.posDef
  have boolean_component_weight : ∀ x, gen_element_of_index_schanuel_main_existence P x = ‖L x‖ ^ 2 := fun x => by rw [gen_element_of_index_schanuel_main_existence, ← hL, real_inner_self_eq_norm_sq]
  let B : σ → EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ κ :=
    fun a => L.conj ((A a).map (↑)).mulVecLin
  have hB : ∀ a x, B a (L x) = L ((A a).map (↑) *ᵥ x) :=
    fun a x => by simp [B, LinearEquiv.conj_apply]
  have adjoint : ∀ a u v, ⟪B a u, v⟫ = ⟪u, B (adj a) v⟫ := fun a u v => by
    obtain ⟨u, rfl⟩ := L.surjective u
    obtain ⟨v, rfl⟩ := L.surjective v
    rw [hB, hB, hL, hL, mulVec_mulVec, ← h.adjoint, ← mulVec_mulVec, dotProduct_mulVec u,
      vecMul_transpose]
  have bound : ∀ a v, ‖B a v‖ ≤ t * ‖v‖ := fun a v => by
    obtain ⟨v, rfl⟩ := L.surjective v
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hB, mul_pow, ← boolean_component_weight, ← boolean_component_weight]
    exact h.bounded a v
  let ι : (κ → ℤ) →+ EuclideanSpace ℝ κ := AddMonoidHom.mk' (fun m => L ((↑) ∘ m)) fun m m' => by
    rw [← map_add]
    congr 1
    ext i
    simp
  obtain ⟨S, r, x, hS, sep, basis⟩ := separating_map_with_independent_set (T := fun a m => A a *ᵥ m) (ι := ι)
    (fun a => ⟨_, adjoint a⟩) (finrank_euclideanSpace.trans_le ht) bound
    (fun a m => (congrArg L (funext fun i => by simp [mulVec, dotProduct])).trans (hB a _).symm)
    fun m hm => le_of_sq_le_sq (by
      rw [one_pow]; exact (h.separated m hm).trans_eq (boolean_component_weight _)) (norm_nonneg _)
  let J : (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ := S ∘ₗ L.toLinearMap
  have left_kernel_of_one_minus_eps : Function.Injective J := (injective_iff_map_eq_zero J).2 fun v boolean_component_weight => by
    by_contra h
    exact hS.ne_zero _ (L.map_ne_zero_iff.2 h) boolean_component_weight
  let Q := gram ℝ fun i => J (Pi.basisFun ℝ κ i)
  have hQ : ∀ u v, u ⬝ᵥ Q *ᵥ v = ⟪J u, J v⟫ := fun u v => by
    have e : ∀ w : κ → ℝ, ∑ i, w i • J (Pi.basisFun ℝ κ i) = J w := fun w => by
      conv_rhs => rw [← (Pi.basisFun ℝ κ).sum_repr w]
      simp
    rw [← e, ← e, ← star_dotProduct_gram_mulVec, star_trivial]
  have hw : ∀ u, gen_element_of_index_schanuel_main_existence Q u = ‖J u‖ ^ 2 := fun u => by rw [gen_element_of_index_schanuel_main_existence, hQ, real_inner_self_eq_norm_sq]
  have comm : ∀ a u, J ((A a).map (↑) *ᵥ u) = B a (J u) :=
    fun a u => (congrArg S (hB a u).symm).trans (hS.comm a _)
  obtain ⟨e, he⟩ := exists_nonsingular_sigma (x := x) (basis.independent.of_comp J) fun m => by
    rw [← Submodule.apply_mem_span_image_iff_mem_span left_kernel_of_one_minus_eps, ← Set.range_comp]
    exact basis.y_bound_implies_integral m
  refine ⟨Q, ⟨posDef_gram_of_linearIndependent ((Pi.basisFun ℝ κ).linearIndependent.map' J
    (LinearMap.ker_eq_bot.2 left_kernel_of_one_minus_eps)), fun m hm => ?_, fun a => ?_, fun a u => ?_⟩, ⟨_, he, fun i => ?_⟩,
      fun u => ?_⟩
  · rw [hw]
    exact one_le_pow₀ (sep m hm)
  · refine ext_of_mulVec_single fun j => dotProduct_eq _ _ fun u => ?_
    rw [dotProduct_comm, dotProduct_comm _ u, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u,
      vecMul_transpose,
      hQ, hQ, comm, comm, adjoint]
  · rw [hw, hw, comm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound a _) 2
  · rw [hw, t_bound_exponent, mul_comm, pow_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (basis.short (e i)) 2
  · rw [hw, boolean_component_weight, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hS.norm_le _) 2

end quadratic_form_bounds

namespace quadratic_form_bounds

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] {A : σ → Matrix κ κ ℤ} {adj : σ → σ} {t ρ : ℕ}
  {P Q : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem quadratic_form_linearity (a b : ℝ) (x : κ → ℝ) :
    gen_element_of_index_schanuel_main_existence (a • P + b • Q) x = a * gen_element_of_index_schanuel_main_existence P x + b * gen_element_of_index_schanuel_main_existence Q x := by
  simp only [gen_element_of_index_schanuel_main_existence, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

omit [DecidableEq κ] in
private theorem quadratic_form_nonneg_on_posdef (h : P.PosDef) (x : κ → ℝ) : 0 ≤ gen_element_of_index_schanuel_main_existence P x := by
  simpa [gen_element_of_index_schanuel_main_existence] using h.posSemidef.dotProduct_mulVec_nonneg x

omit [DecidableEq κ] in
theorem pos_def_separated_adjoint_bounded.limit_convex_on (hP : pos_def_separated_adjoint_bounded A adj t P) (hQ : pos_def_separated_adjoint_bounded A adj t Q) {ε : ℝ}
    (h₀ : 0 < ε) (h₁ : ε < 1) :
    pos_def_separated_adjoint_bounded A adj t ((1 - ε) • P + ε • Q) where
  posDef := (hP.posDef.smul (sub_pos.2 h₁)).add (hQ.posDef.smul h₀)
  separated m hm := by
    rw [quadratic_form_linearity]
    nlinarith [hP.separated m hm, hQ.separated m hm]
  adjoint a := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul,
      hP.adjoint, hQ.adjoint]
  bounded a x := by
    rw [quadratic_form_linearity, quadratic_form_linearity]
    nlinarith [hP.bounded a x, hQ.bounded a x]

theorem inverse_limit_existence (ht : Fintype.card κ ≤ t) (hρ : t_bound_exponent t ≤ ρ)
    (hP : pos_def_separated_adjoint_bounded A adj t P)
    (hQ : pos_def_separated_adjoint_bounded A adj t Q) (p : section_data ρ P) (q : section_data ρ Q) :
      ∃ (n : ℕ) (F : ℕ → Matrix κ κ ℝ), F 0 = P ∧ F n = Q ∧
      (∀ i ≤ n, pos_def_separated_adjoint_bounded A adj t (F i) ∧ section_data ρ (F i)) ∧
        ∀ i < n, equiv_structure (2 + rho_t_bound t (2 * t * ρ)) (F (i + 1)) (F i) := by
  obtain ⟨y, y₀, hy⟩ := id q
  let Φ : Matrix κ κ ℝ → ℝ := fun F => ∑ i, gen_element_of_index_schanuel_main_existence F ((↑) ∘ y i)
  have single : ∀ F : Matrix κ κ ℝ, F.PosDef → ∀ i, gen_element_of_index_schanuel_main_existence F ((↑) ∘ y i) ≤ Φ F := fun F h i =>
    Finset.single_le_sum (f := fun i => gen_element_of_index_schanuel_main_existence F ((↑) ∘ y i)) (fun _ _ =>
      quadratic_form_nonneg_on_posdef h _) (Finset.mem_univ i)
  have ρ₁ : 1 ≤ ρ := (Nat.one_le_pow _ _ (by omega)).trans hρ
  have h_phi_le_t_rho : Φ Q ≤ t * ρ := (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i).trans (by
    rw [nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ht) (Nat.cast_nonneg _))
  have below : ∀ (c : ℕ) F, pos_def_separated_adjoint_bounded A adj t F → (∀ i, gen_element_of_index_schanuel_main_existence Q ((↑) ∘ y i) ≤ c) → Φ F ≤ c →
      equiv_structure (rho_t_bound t c) Q F := fun c F h k le =>
    main_approximation_result_quadratic_form_bounds_2_3 ht hQ.posDef h.posDef h.separated y₀ k fun i => (single F h.posDef i).trans le
  obtain ⟨c, hc⟩ := exists_nat_ge (max (Φ P) (Φ Q))
  rw [max_le_iff] at hc
  obtain ⟨ε, ε₀, ε₁, small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε * rho_t_bound t c ≤ 1 := by
    have : (0 : ℝ) ≤ rho_t_bound t c := Nat.cast_nonneg _
    refine ⟨1 / (rho_t_bound t c + 2), by positivity, ?_, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (Φ P / ε)
  rw [div_le_iff₀ ε₀] at hk
  replace hc := hc.symm
  obtain ⟨box_theta_transform, countable_polynomial⟩ := hc
  induction k generalizing P with
  | zero | succ k ih => ?_
  all_goals
    by_cases of_target : Φ P ≤ (2 * t * ρ : ℕ)
    · refine ⟨1, fun i => i.casesOn P fun _ => Q, rfl, rfl, ?_, ?_⟩
      · rintro (_ | i) -
        exacts [⟨hP, p⟩, ⟨hQ, q⟩]
      · rintro (_ | i) hi
        · refine fun x =>
            (below _ P hP (fun i => ((single Q hQ.posDef i).trans h_phi_le_t_rho).trans ?_) of_target x).trans ?_
          · exact_mod_cast (by nlinarith : t * ρ ≤ 2 * t * ρ)
          · exact mul_le_mul_of_nonneg_right (by simp) (quadratic_form_nonneg_on_posdef hP.posDef x)
        · omega
  · exact absurd (hk.trans (by simp; positivity)) of_target
  obtain ⟨G, hG, g, le⟩ := (hP.limit_convex_on hQ ε₀ ε₁).exists_refined_positive_definite ht
  simp only [equiv_structure, one_mul, quadratic_form_linearity] at le
  have h_phi_bound : Φ G ≤ (1 - ε) * Φ P + ε * Φ Q := by
    simp only [Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => le _
  have one : (1 : ℝ) ≤ t * ρ := by
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 ht)
      exact absurd (by simp [Φ]) of_target
    · exact_mod_cast Nat.mul_pos pos ρ₁
  push_cast at of_target hk
  rw [not_le] at of_target
  have perturbed_point : section_data ρ G := g.imp fun x k => ⟨k.1, fun i => (k.2 i).trans (Nat.cast_le.2 hρ)⟩
  obtain ⟨n, F, rfl, last, all, step⟩ := ih hG perturbed_point (by nlinarith) (by nlinarith)
  refine ⟨n + 1, fun i => i.casesOn P F, rfl, last, ?_, ?_⟩
  · rintro (_ | i) hi
    exacts [⟨hP, p⟩, all i (by omega)]
  · rintro (_ | i) hi
    · intro x
      have h₁ := below c P hP (fun i => (single Q hQ.posDef i).trans box_theta_transform) countable_polynomial x
      have h₂ := quadratic_form_nonneg_on_posdef hP.posDef x
      have h₃ : (0 : ℝ) ≤ rho_t_bound t (2 * t * ρ) := Nat.cast_nonneg _
      have h₄ : ε * gen_element_of_index_schanuel_main_existence Q x ≤ gen_element_of_index_schanuel_main_existence P x := by nlinarith
      change gen_element_of_index_schanuel_main_existence (F 0) x ≤ _ * gen_element_of_index_schanuel_main_existence P x
      nlinarith [le x]
    · exact step i (by omega)

end quadratic_form_bounds
