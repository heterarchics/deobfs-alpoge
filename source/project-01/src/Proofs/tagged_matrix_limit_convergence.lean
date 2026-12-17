module

public import Proofs.matrix_exponent_subadditivity

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.tagged_matrix_limit_convergence
variable {S C R ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {𝒜 : S → Type}
  [∀ σ, Fintype (𝒜 σ)] (F : Flat) {𝒰 : Filter S} {s : ℝ}

omit [∀ σ, Fintype (𝒜 σ)] in
theorem parameter_existence_main_multivariable_approximation {u : C → ∀ σ, weighted_family (𝒜 σ)} (hu : vanishing_weight_condition 𝒰 u) (c : ι → C) :
    ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧ ∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ := by
  have h0 (σ i) : 0 ≤ (u (c i) σ).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz := Real.iSup_nonneg fun _ => norm_nonneg _
  refine ⟨fun σ => ∑ i, (u (c i) σ).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz, by simpa using tendsto_finsetSum univ fun i _ => hu (c i),
    fun σ => sum_nonneg fun i _ => h0 σ i, fun σ i l => ?_⟩
  exact (le_ciSup (f := fun l => ‖(u (c i) σ).d l‖) (Finite.bddAbove_range _) l).trans
    (single_le_sum (fun i _ => h0 σ i) (mem_univ i))

omit [∀ σ, Fintype (𝒜 σ)] in
theorem uniform_bound_exists_two_families {u : C → ∀ σ, weighted_family (𝒜 σ)} {t : R → ∀ σ, weighted_family (𝒜 σ)} (hu : vanishing_weight_condition 𝒰 u) (ht : vanishing_weight_condition 𝒰 t)
    (c : ι → C) (r : κ → R) : ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧
      (∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ) ∧ ∀ σ k l, ‖(t (r k) σ).d l‖ ≤ ρ σ := by
  obtain ⟨ρ, h, h0, hρ⟩ := parameter_existence_main_multivariable_approximation hu c
  obtain ⟨ρ', h', k_nonneg_2, h_one_le_rho⟩ := parameter_existence_main_multivariable_approximation ht r
  exact ⟨fun σ => ρ σ + ρ' σ, by simpa using h.add h', fun σ => add_nonneg (h0 σ) (k_nonneg_2 σ),
    fun σ i l => (hρ σ i l).trans (le_add_of_nonneg_right (k_nonneg_2 σ)),
    fun σ k l => (h_one_le_rho σ k l).trans (le_add_of_nonneg_left (h0 σ))⟩

theorem tendsto_exp_correction {f ρ : S → ℝ} {x : ℝ} (hf : Tendsto f 𝒰 (𝓝 x)) (h : Tendsto ρ 𝒰 (𝓝 0)) (c : ℝ) :
    Tendsto (fun σ => f σ * Real.exp (Real.pi * ρ σ * c / s)) 𝒰 (𝓝 x) := by
  simpa using hf.mul (((h.const_mul Real.pi).mul_const c).div_const s).rexp

theorem tendsto_exponent_perturbation (hs : 0 < s) {P : S → flat_instance_indexed_norm_entropy_fiber} {x : ℝ} (hP : Tendsto (fun σ => (P σ).ex F s) 𝒰 (𝓝 x))
    {ρ : S → ℝ} (h : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) :
    Tendsto (fun σ => (P σ).ex F (s + 4 * ρ σ)) 𝒰 (𝓝 x) := by
  have hG : Tendsto (fun σ => s / (s + 4 * ρ σ)) 𝒰 (𝓝 1) := by
    simpa [hs.ne', Pi.div_def] using
      (tendsto_const_nhds (x := s)).div ((h.const_mul 4).const_add s) (by simpa using hs.ne')
  have := hP.rpow hG (Or.inr one_pos)
  rw [Real.rpow_one] at this
  exact this.congr fun σ => (flat_instance_indexed_norm_entropy_fiber.ex_scale_G F hs (by linarith [h0 σ]) _).symm

variable (s) (u : C → ∀ σ, weighted_family (𝒜 σ)) (t : R → ∀ σ, weighted_family (𝒜 σ))

def iterate_next (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (σ : S) : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action s (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h)) m

variable (𝒰) in
def structure_good_function (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (x : ℝ) : Prop :=
  Tendsto (fun σ => (iterate_next s u t b a m σ).ex F s) 𝒰 (𝓝 x)

variable {F s u t} {b : κ → Tag R} {a : ι → Tag C} {m m' : Matrix κ ι ℚ} {x y z : ℝ}

theorem bounded_tagged_matrix_ex (hs : 0 < s) (hu : vanishing_weight_condition 𝒰 u) (ht : vanishing_weight_condition 𝒰 t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in 𝒰, (computable_pair_computable_function_closure_5_2 s (t r σ) (u c σ)).ex F s ≤ B) (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : ∃ B : ℝ, ∀ᶠ σ in 𝒰, |(iterate_next s u t b a m σ).ex F s| ≤ B := by
  choose B hB using hb
  obtain ⟨ρ, h, h0, hρ, h_one_le_rho⟩ := uniform_bound_exists_two_families hu ht (fun i => (a i).c) fun k => (b k).c
  have h2 : 0 < 2 * s := by linarith
  refine ⟨(∑ k, ∑ i, Real.exp ((-(s * (b k).h) + s * (a i).h) / (2 * s)) * B (a i).c (b k).c ^ (s / (2 * s))) ^
    (2 * s / s), ?_⟩
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < s / 4 by linarith),
    eventually_all.2 fun k => eventually_all.2 fun i => hB (a i).c (b k).c] with σ hσ hσ'
  have hle := exponent_entrywise_bound F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
    (fun i => (u (a i).c σ).up (s * (a i).h)) hs.le m (h0 σ) (h_one_le_rho σ) (hρ σ) (by linarith) h2
  rw [abs_of_nonneg (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..), flat_instance_indexed_norm_entropy_fiber.ex_scale_G F h2 hs]
  refine Real.rpow_le_rpow (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..) (hle.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_))
    (div_pos h2 hs).le
  rw [ex_exp_shift, flat_instance_indexed_norm_entropy_fiber.ex_scale_G F hs h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 ..) (hσ' k i) (div_pos hs h2).le)
    (Real.exp_pos _).le

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem up_monotone_in_argument_tagged_matrix_limit_convergence_2 (e : C → ∀ σ, weighted_family (𝒜 σ)) (σ : S) {c c' : C} (h : c = c') {x x' : ℝ} (hx : x ≤ x') :
    ((e c σ).up x).structure_dominance_transitive_closure ((e c' σ).up x') :=
  h ▸ ((weighted_family.Loc.Le_refl _).up hx).mapped_sub (weighted_family.auxiliary_data_spectral_sl2_analytic.Le_refl (e c σ))

variable [𝒰.NeBot]

theorem structure_good_function.mod_index (hs : 0 < s) (hu : vanishing_weight_condition 𝒰 u) {a' : ι' → Tag C} {q : Matrix ι ι' ℚ}
    (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) (h : structure_good_function F 𝒰 s u t b a m x) (h' : structure_good_function F 𝒰 s u t b a' (m * q) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := parameter_existence_main_multivariable_approximation hu fun i => (a i).c
  exact le_of_tendsto_of_tendsto' h' (tendsto_exp_correction h hρ _) fun σ => exponent_right_multiplication_bound F _ _ _ m q
    (fun i i' e => up_monotone_in_argument_tagged_matrix_limit_convergence_2 u σ (hq i i' e).1 (mul_le_mul_of_nonneg_left (hq i i' e).2 hs.le)) (h0 σ) (hd σ) hs

theorem structure_good_function.row (hs : 0 < s) (ht : vanishing_weight_condition 𝒰 t) {b' : κ' → Tag R} {p : Matrix κ' κ ℚ}
    (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (h : structure_good_function F 𝒰 s u t b a m x) (h' : structure_good_function F 𝒰 s u t b' a (p * m) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := parameter_existence_main_multivariable_approximation ht fun k => (b k).c
  exact le_of_tendsto_of_tendsto' h' (tendsto_exp_correction h hρ _) fun σ => exponent_left_multiplication_bound F _ _ _ m p
    (fun k' k e => up_monotone_in_argument_tagged_matrix_limit_convergence_2 t σ (hp k' k e).1.symm (neg_le_neg (mul_le_mul_of_nonneg_left (hp k' k e).2 hs.le)))
    (h0 σ) (hd σ) hs

theorem structure_good_function.add (hs : 0 < s) (hu : vanishing_weight_condition 𝒰 u) (ht : vanishing_weight_condition 𝒰 t) (h : structure_good_function F 𝒰 s u t b a m x)
    (h' : structure_good_function F 𝒰 s u t b a m' y) (h'' : structure_good_function F 𝒰 s u t b a (m + m') z) : z ≤ x + y := by
  obtain ⟨ρ, hρ, h0, hd, hd'⟩ := uniform_bound_exists_two_families hu ht (fun i => (a i).c) fun k => (b k).c
  refine le_of_tendsto_of_tendsto' (tendsto_exponent_perturbation F hs h'' hρ h0)
    ((tendsto_exponent_perturbation F hs h hρ h0).add (tendsto_exponent_perturbation F hs h' hρ h0)) fun σ => ?_
  have := exponent_subadditivity F (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h))
    hs.le (fun j : Bool => cond j m m') (h0 σ) (hd' σ) (hd σ) le_rfl (by linarith [h0 σ])
  rwa [Fintype.sum_bool, Fintype.sum_bool] at this

theorem structure_good_function.parametrized_family_existence (hs : 0 < s) (ρ : κ → Bool) (γ : ι → Bool) (hm : ∀ k i, m k i ≠ 0 → ρ k = γ i)
    (h : structure_good_function F 𝒰 s u t b a (fun k i => if ρ k = true then m k i else 0) x)
    (h' : structure_good_function F 𝒰 s u t b a (fun k i => if ρ k = false then m k i else 0) y) (h'' : structure_good_function F 𝒰 s u t b a m z) :
    x + y ≤ z := by
  refine le_of_tendsto_of_tendsto' (Tendsto.add h h') h'' fun σ => ?_
  have := exponent_row_partition_bound F (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h))
    m ρ γ hm hs
  rwa [Fintype.sum_bool] at this

theorem structure_good_function.limit_value_degree_bound (hs : 0 < s) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (hm : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (h : structure_good_function F 𝒰 s u t b a (fun k i => if ρ k + γ i = e then m k i else 0) x) (h' : structure_good_function F 𝒰 s u t b a m y) :
    x ≤ y :=
  le_of_tendsto_of_tendsto' h h' fun _ => exponent_degree_filter_bound F _ _ m ρ γ e hm hs

theorem structure_good_function.shift (hs : 0 < s) (c d : ℝ) (h : structure_good_function F 𝒰 s u t b a m x)
    (h' : structure_good_function F 𝒰 s u t (Tag.up d ∘ b) (Tag.up c ∘ a) m y) : y = Real.exp (c - d) * x := by
  refine tendsto_nhds_unique h' ((h.const_mul _).congr fun σ => ?_)
  have e : (-(s * d) + s * c) / s = c - d := by field_simp; ring
  rw [iterate_next, ← e, ← exponent_shift_scaling]
  simp only [iterate_next, weighted_family.up, Function.comp, Tag.up, mul_add, neg_add, add_assoc]

open Classical in
private def if_then_pick (f : ι → ι') : Matrix ι ι' ℚ := fun i i' => if f i = i' then 1 else 0

omit [Fintype ι] [Fintype ι'] in
private theorem eq_of_nonzero_indicator {f : ι → ι'} {i i'} (h : if_then_pick f i i' ≠ 0) : f i = i' := not_not.1 fun e => h (ite_eq_right e)

theorem existence_of_r_from_matrix_bound (hs : 0 < s) (hu : vanishing_weight_condition 𝒰 u) (ht : vanishing_weight_condition 𝒰 t)
    (N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → Tag R) → (ι → Tag C) → Matrix κ ι ℚ → ℝ≥0)
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      structure_good_function F 𝒰 s u t b a m (N b a m)) : ∃ r : finite_gen_and_algebraic_trivial C R, asymptotic_convergence_condition F 𝒰 s u t r ∧ r.good_shift_structure := by
  have sub {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ' → Tag R) (a : ι' → Tag C)
      (m : Matrix κ' ι' ℚ) (f : κ → κ') (e : ι → ι') : (N (b ∘ f) (a ∘ e) (m.submatrix f e) : ℝ) ≤ N b a m := by
    have h : m.submatrix f e = if_then_pick f * m * (if_then_pick e).transpose := by
      classical
      ext k i
      simp [Matrix.mul_apply, if_then_pick]
    rw [h]
    exact (structure_good_function.mod_index hs hu (fun _ _ h => (congrArg a (eq_of_nonzero_indicator h)).le) (hN ..) (hN ..)).trans
      (structure_good_function.row hs ht (fun _ _ h => (congrArg b (eq_of_nonzero_indicator h)).ge) (hN ..) (hN ..))
  have ext {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ' → Tag R) (a : ι' → Tag C)
      (m : Matrix κ ι ℚ) (f : κ → κ') (e : ι → ι') :
      (N b a ((if_then_pick f).transpose * m * if_then_pick e) : ℝ) ≤ N (b ∘ f) (a ∘ e) m :=
    (structure_good_function.mod_index hs hu (fun _ _ h => (congrArg a (eq_of_nonzero_indicator h)).ge) (hN ..) (hN ..)).trans
      (structure_good_function.row hs ht (fun _ _ h => (congrArg b (eq_of_nonzero_indicator h)).le) (hN ..) (hN ..))
  refine ⟨⟨N, fun b a => ?_, fun b a a' m q h => structure_good_function.mod_index hs hu h (hN ..) (hN ..),
    fun b b' a m p h => structure_good_function.row hs ht h (hN ..) (hN ..), @fun ι ι' κ κ' _ _ _ _ b b' a a' m m' w => ?_⟩, hN,
    fun b a m c => ?_, fun b a m c => ?_⟩
  · exact NNReal.coe_injective (tendsto_nhds_unique (hN b a 0)
      (tendsto_const_nhds.congr fun _ => (zero_matrix_exponent_zero F _ _).symm))
  · have lower : (N b a m : ℝ) + N b' a' m' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m') := by
      refine le_trans (add_le_add ?_ ?_) (structure_good_function.parametrized_family_existence hs Sum.isLeft Sum.isLeft ?_ (hN ..) (hN ..) (hN ..))
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = true then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inl Sum.inl
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = false then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inr Sum.inr
      · rintro (k | k) (i | i) <;> simp
    have upper : (N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m') : ℝ) ≤ N b a m + N b' a' m' := by
      have e : Matrix.fromBlocks m 0 0 m' =
          (if_then_pick (ι' := κ ⊕ κ') Sum.inl).transpose * m * if_then_pick (ι' := ι ⊕ ι') Sum.inl +
          (if_then_pick (ι' := κ ⊕ κ') Sum.inr).transpose * m' * if_then_pick (ι' := ι ⊕ ι') Sum.inr := by
        classical
        ext (k | k) (i | i) <;> simp [Matrix.mul_apply, if_then_pick]
      rw [e]
      exact (structure_good_function.add hs hu ht (hN ..) (hN ..) (hN ..)).trans (add_le_add (ext ..) (ext ..))
    refine ⟨NNReal.coe_injective (le_antisymm upper lower), lower.trans (structure_good_function.limit_value_degree_bound hs
      (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1) 1 ?_ ?_ (hN ..))⟩
    · rintro (k | k) (i | i) <;> simp
    · refine (congrArg (structure_good_function F 𝒰 s u t _ _ · _) ?_).mp (hN _ _ (Matrix.fromBlocks m 0 0 m'))
      ext (k | k) (i | i) <;> simp
  · have e : Tag.up 0 ∘ b = b := funext fun k => Tag.ext rfl (add_zero _)
    simpa using structure_good_function.shift hs c 0 (hN b a m) (e.symm ▸ hN b (Tag.up c ∘ a) m)
  · have e : Tag.up 0 ∘ a = a := funext fun k => Tag.ext rfl (add_zero _)
    simpa using structure_good_function.shift hs 0 c (hN b a m) (e.symm ▸ hN (Tag.up c ∘ b) a m)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.tagged_matrix_limit_convergence
