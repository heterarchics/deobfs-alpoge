import Proofs.p_adic_l_function_data

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.G
open Matrix
open scoped Kronecker PowerSeries
variable {p : ℕ} [Fact p.Prime] {S : full_setup_structure p} {N : Subgroup S.G} {ι ι' τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype τ] [DecidableEq τ] {ρ : S.G → Matrix ι ι ℚ_[p]} {ρ' : S.G → Matrix ι' ι' ℚ_[p]}
  {Θ : Matrix ι ι S.Λ} {tiling_type : Matrix ι' ι' S.Λ}

def hypothesis_structure_nonzero_weights (N : Subgroup S.G) (ρ : S.G → Matrix ι ι ℚ_[p]) (Θ : Matrix ι ι S.Λ) : Prop := S.partition_data ρ ∧ S.is_homomorphism_on N ρ ∧ S.is_axiomatic_p_adic_lfun ρ Θ
theorem congruent_subgroup_complement_approximation (h : S.is_axiomatic_p_adic_lfun ρ Θ) : ∃ (B B' : Matrix ι ι S.Λ) (C : ℝ), ∃ N ∈ S.𝒪, 0 ≤ C ∧ B * B' = 1 ∧ ∀ g ∈ N,
    (∀ k ∈ N, (B' * S.up (ρ g) * B.map (S.a g)).map (S.a k) = B' * S.up (ρ g) * B.map (S.a g)) ∧ ∀ C', C ≤ C' →
    seminorm_structure (C' * ‖S.z g‖ ^ 2) (S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • Θ) ∧ seminorm_structure (C' * ‖S.z g‖) (S.up (ρ g) * B.map (S.a g) * B' - 1) := by
  obtain ⟨B, B', C, N, a, b, c⟩ := h
  refine ⟨B, B', |C| + ‖fun i : ι × ι => Θ i.1 i.2‖, N, a, by positivity, b, fun g m => ⟨fun k n => Matrix.ext fun i j =>
    (c g m).1 i j k n, fun C' l => ⟨fun i j => ((c g m).2 i j).trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans l)) (sq_nonneg _)), fun i j => ?_⟩⟩⟩
  have z : ‖S.z g‖ ≤ 1 := ((S.χ g : ℤ_[p]) - 1).2
  rw [← sub_add_cancel (_ - 1) (S.z g • Θ), Matrix.add_apply, Matrix.smul_apply]
  refine (norm_add_le_of_le ((c g m).2 i j) ((norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (norm_le_pi_norm
    (fun i : ι × ι => Θ i.1 i.2) (i, j)) (norm_nonneg _)))).trans (le_trans ?_ (mul_le_mul_of_nonneg_right l (norm_nonneg _)))
  rw [add_mul, mul_comm ‖S.z g‖]
  exact add_le_add (mul_le_mul (le_abs_self C) (pow_le_of_le_one (norm_nonneg _) z two_ne_zero) (sq_nonneg _) (abs_nonneg C)) le_rfl
theorem multiset_product_of_family (hN : ∀ N ∈ S.𝒪, ∀ N' ∈ S.𝒪, ∃ N'' ∈ S.𝒪, N'' ≤ N ⊓ N')
    (op d : ∀ {R : Type} [CommRing R], Matrix ι ι R → Matrix ι' ι' R → Matrix τ τ R)
    (one : ∀ {R : Type} [CommRing R], op (R := R) 1 1 = 1 ∧ d (R := R) 0 0 = 0)
    (mul : ∀ {R : Type} [CommRing R] A B A' B', op (R := R) (A * B) (A' * B') = op A A' * op B B')
    (map : ∀ {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') A B, (op A B).map f = op (A.map f) (B.map f))
    (submatrix_2 : ∀ z : ℚ_[p], z • d Θ tiling_type = d (z • Θ) (z • tiling_type))
    (modular_form_norm_estimates : ∀ {R : Type} [NormedCommRing R] {A B a b} {r s : ℝ}, 0 ≤ r → seminorm_structure r (A - 1 - a) → seminorm_structure r (B - 1 - b) → seminorm_structure s (A - 1) →
      seminorm_structure s (B - 1) → seminorm_structure (r + r + s * s) (op (R := R) A B - 1 - d a b)) (h : hypothesis_structure_nonzero_weights N ρ Θ) (h' : hypothesis_structure_nonzero_weights N ρ' tiling_type) :
    hypothesis_structure_nonzero_weights N (fun g => op (ρ g) (ρ' g)) (d Θ tiling_type) := by
  refine ⟨fun ε e => ?_, ⟨by simp only [h.2.1.1, h'.2.1.1, one.1], fun g a k b => by
    simp only [h.2.1.2 g a k b, h'.2.1.2 g a k b, mul]⟩, ?_⟩
  · have δ := lt_min one_pos (div_pos e three_pos)
    obtain ⟨⟨M, a, b⟩, M', a', b'⟩ := And.intro (h.1 _ δ) (h'.1 _ δ)
    refine (hN M a M' a').imp fun K k => ⟨k.1, fun g m i j => ?_⟩
    have := modular_form_norm_estimates (a := 0) (b := 0) δ.le (by rw [sub_zero]; exact b g (k.2 m).1) (by rw [sub_zero]; exact b' g (k.2 m).2)
      (b g (k.2 m).1) (b' g (k.2 m).2) i j
    rw [one.2, sub_zero] at this
    exact this.trans (by nlinarith [min_le_left 1 (ε / 3), min_le_right 1 (ε / 3)])
  obtain ⟨⟨B, D, C, M, a, c, e, b⟩, B', D', C', M', a', c', e', b'⟩ := And.intro (congruent_subgroup_complement_approximation h.2.2) (congruent_subgroup_complement_approximation h'.2.2)
  obtain ⟨K, k, l⟩ := hN M a M' a'
  have mp : ∀ g A B, (op A B).map (S.a g) = op (A.map (S.a g)) (B.map (S.a g)) := fun g => map (S.a g : S.Λ →+* S.Λ)
  refine ⟨op B B', op D D', C + C' + (C + C') + (C + C') ^ 2, K, k, by rw [← mul, e, e', one.1], fun g m => ?_⟩
  simp only [show S.up (op (ρ g) (ρ' g)) = op (S.up (ρ g)) (S.up (ρ' g)) from map _ _ _, mp, ← mul, submatrix_2]
  obtain ⟨⟨u, v⟩, u', v'⟩ := And.intro ((b g (l m).1).2 _ (le_add_of_nonneg_right c')) ((b' g (l m).2).2 _ (le_add_of_nonneg_left c))
  exact ⟨fun i j x n => congrFun₂ ((mp x _ _).trans (congrArg₂ _ ((b g (l m).1).1 x (l n).1) ((b' g (l m).2).1 x (l n).2))) i j,
    fun i j => (modular_form_norm_estimates (by positivity) u u' v v' i j).trans_eq (by ring)⟩
def probability_x {R : Type} [CommRing R] [Algebra ℚ_[p] R] (c : Matrix ι ι ℚ_[p]) (A : Matrix ι ι R) : R := ∑ i, ∑ j, c i j • A i j
theorem matrix_coefficient_pairing_linear {R : Type} [CommRing R] [Algebra ℚ_[p] R] (c : Matrix ι ι ℚ_[p]) (w : τ → R) (A : τ → Matrix ι ι R) :
    probability_x c (∑ l, w l • A l) = ∑ l, w l * probability_x c (A l) := by
  simp only [probability_x, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, Finset.mul_sum, mul_smul_comm,
    Finset.sum_comm (γ := τ)]
theorem vanishing_of_matrix_power (existence_of_theta : main_existence_property_pade_approximation_main_3) (nat : intertwiner_compatibility) {ζ A} (cp : CompleteSpace S.Λ) (existence_of_torsion_free_subalgebra : S.hypotheses_structure_linearization_hypotheses ζ A) (n : N ∈ S.𝒪) (h : hypothesis_structure_nonzero_weights N ρ Θ)
    {c : Matrix ι ι ℚ_[p]} (z : ∀ g ∈ N, probability_x c (ρ g) = 0) (k : ℕ) : probability_x c (Θ ^ k) = 0 := by
  obtain ⟨m, a, a1, a2, a3⟩ : ∃ m, ∃ a : Fin m → Matrix ι ι ℚ_[p], (∀ i, a i ∈ ρ '' N) ∧ Submodule.span ℚ_[p] (Set.range a) =
    Submodule.span ℚ_[p] (ρ '' N) ∧ LinearIndependent ℚ_[p] a := ⟨_, Submodule.exists_fun_fin_finrank_span_eq _ _⟩
  obtain ⟨φ, hφ⟩ := (Fintype.linearCombination ℚ_[p] a).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 a3.fintypeLinearCombination_injective)
  replace hφ : ∀ x, φ (∑ i, x i • a i) = x := LinearMap.congr_fun hφ
  have ex : ∀ g ∈ N, ρ g = ∑ i, φ (ρ g) i • a i := fun g u => by
    obtain ⟨x, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (a2.ge (Submodule.subset_span ⟨g, u, rfl⟩))
    rw [← e, hφ]
  obtain ⟨L, hL⟩ : ∃ L : Matrix ι ι ℚ_[p] →ₗ[ℚ_[p]] Matrix (Fin m) (Fin m) ℚ_[p], ∀ B i j, L B i j = φ (B * a j) i :=
    ⟨LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.proj i ∘ₗ φ ∘ₗ LinearMap.mulRight _ (a j), fun _ _ _ => rfl⟩
  have L1 : L 1 = 1 := Matrix.ext fun i j => by
    simpa [hL, Pi.single_apply, Matrix.one_apply] using congrFun (hφ (Pi.single j 1)) i
  have period_domain_implies_product_expansion : ∀ g ∈ N, ∀ j, ρ g * a j = ∑ i, L (ρ g) i j • a i := fun g u j => by
    obtain ⟨g', u', e⟩ := a1 j
    simp only [hL]
    rw [← e, ← h.2.1.2 g u g' u']
    exact ex _ (mul_mem u u')
  have matrix_entry_bound_conjTranspose : S.partition_data fun g => L (ρ g) := fun ε e => by
    obtain ⟨C, C0, b⟩ := (LinearMap.toContinuousLinearMap (@id ((ι → ι → ℚ_[p]) →ₗ[ℚ_[p]] Fin m → Fin m → ℚ_[p]) L)).bound
    refine (h.1 _ (div_pos e C0)).imp fun K k => ⟨k.1, fun g u i j => ?_⟩
    rw [← L1, ← map_sub]
    exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm (G := fun _ => Fin m → ℚ_[p]) (L _) i).trans ((b _).trans ((le_div_iff₀' C0).1
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 (k.2 g u i)))))
  obtain ⟨M, m1, double_poly_map⟩ := matrix_entry_bound_conjTranspose _ (pow_pos (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) 20)
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse⟩ := (existence_of_torsion_free_subalgebra.top_divides_y0 N n).2.2.1 M m1
  obtain ⟨_, existence_of_theta⟩ := existence_of_theta p S ζ A cp existence_of_torsion_free_subalgebra K matrix_right_inverse
  obtain ⟨T, t, -⟩ := existence_of_theta _ _ matrix_entry_bound_conjTranspose ⟨by simp only [h.2.1.1, L1], fun g u g' u' => Matrix.ext fun i j => by
    simp only [h.2.1.2 g (matrix_left_inverse u).1 g' (matrix_left_inverse u').1]
    rw [hL, mul_assoc, period_domain_implies_product_expansion g' (matrix_left_inverse u').1, Finset.mul_sum, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_smul_comm, map_smul, Pi.smul_apply, ← hL]; exact mul_comm _ _⟩ fun g u => double_poly_map g (matrix_left_inverse u).2
  have st : ∀ j, Θ * S.up (a j) = ∑ i, T i j • S.up (a i) := fun j => Matrix.ext fun y x => (congrFun₂ (nat p S ζ A cp existence_of_torsion_free_subalgebra _ _ _ ρ
    (of fun y j => a j y x) T Θ t h.2.2 ⟨N, n, fun g u => Matrix.ext fun y j => ((Finset.sum_congr rfl fun i _ =>
      mul_comm (a i y x) (L (ρ g) i j)).trans ((congrFun₂ (period_domain_implies_product_expansion g u j) y x).trans (Matrix.sum_apply _ _ _ _)).symm :)⟩) y j).symm.trans
        ((Finset.sum_congr rfl fun i _ => mul_comm (S.up (a i) y x) (T i j)).trans (Matrix.sum_apply y x Finset.univ fun i => T i j • S.up (a i)).symm)
  have : ∀ j, probability_x c (Θ ^ k * S.up (a j)) = 0 := by
    induction k with
    | zero =>
      exact fun j => (a1 j).elim fun g u => by
        simpa [probability_x, Algebra.smul_def, full_setup_structure.up, u.2] using congrArg (algebraMap ℚ_[p] S.Λ) (z g u.1)
    | succ k ih =>
      exact fun j => by simp only [pow_succ, mul_assoc, st, Finset.mul_sum, mul_smul_comm, matrix_coefficient_pairing_linear, ih, mul_zero,
        Finset.sum_const_zero]
  have e := congrArg (Algebra.ofId ℚ_[p] S.Λ).mapMatrix (h.2.1.1.symm.trans (ex 1 N.one_mem))
  rw [← mul_one (Θ ^ k), (map_one _).symm.trans e, map_sum, Finset.mul_sum]
  simp only [map_smul, mul_smul_comm, ← algebraMap_smul S.Λ (φ _ _), matrix_coefficient_pairing_linear]
  exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (this j)
def root_system_parameters (Θ : Matrix ι ι S.Λ) : Matrix ι ι S.Λ⟦X⟧ := of fun i j => .mk fun k => ((k.factorial : ℚ_[p])⁻¹ • Θ ^ k) i j
theorem exponential_of_tensor_sum : root_system_parameters (Θ ⊗ₖ (1 : Matrix ι' ι' S.Λ) + (1 : Matrix ι ι S.Λ) ⊗ₖ tiling_type) = root_system_parameters Θ ⊗ₖ root_system_parameters tiling_type := Matrix.ext fun i j => PowerSeries.ext fun k => by
  have nat_poly_bound_growth_bound_predicates : ∀ (A : Matrix ι ι S.Λ) (B : Matrix ι' ι' S.Λ) n, (A ⊗ₖ B) ^ n = (A ^ n) ⊗ₖ (B ^ n) := fun A B n => by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ, ih, mul_kronecker_mul]
  rw [kroneckerMap_apply, PowerSeries.coeff_mul]
  simp only [root_system_parameters, of_apply, PowerSeries.coeff_mk]
  rw [Commute.add_pow' (show _ * _ = _ * _ by simp [← mul_kronecker_mul]), Finset.smul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ m => ?_
  obtain rfl : a + b = k := by simpa using m
  rw [nat_poly_bound_growth_bound_predicates, nat_poly_bound_growth_bound_predicates, ← mul_kronecker_mul, one_pow, one_pow, mul_one, one_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, Nat.cast_add_choose,
    div_eq_mul_inv, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), mul_inv]
  exact (smul_mul_smul_comm _ _ _ _).symm

theorem transfer_growth_bound : to_p_adic_l_function_existence_3 := fun existence_of_theta nat p _ S ζ A cp existence_of_torsion_free_subalgebra κ _ _ ρ N n Θ Q h1 h2 h3 z M => by
  have hN := fun N n => (existence_of_torsion_free_subalgebra.top_divides_y0 N n).2.2.1
  obtain ⟨ι, _, _, ρ', tiling_type, c, g, e1, e2⟩ : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ' : S.G → Matrix ι ι ℚ_[p]),
      ∃ (tiling_type : Matrix ι ι S.Λ) (c : Matrix ι ι ℚ_[p]), hypothesis_structure_nonzero_weights N ρ' tiling_type ∧ (∀ g, MvPolynomial.eval (fun i : κ × κ => ρ g i.1 i.2) Q = probability_x c (ρ' g)) ∧
        MvPolynomial.aeval (fun i : κ × κ => root_system_parameters Θ i.1 i.2) Q = probability_x c (root_system_parameters tiling_type) := by
    clear z
    induction Q using MvPolynomial.induction_on with
    | C a =>
      exact ⟨Unit, _, _, fun _ => 1, 0, fun _ _ => a, ⟨fun ε e => ⟨N, n, fun _ _ _ _ => by simpa using e.le⟩,
        ⟨rfl, fun _ _ _ _ => (mul_one _).symm⟩, 1, 1, 0, N, n, mul_one _, fun g _ => by simp [full_setup_structure.up, full_setup_structure.symplectic_structure, seminorm_structure]⟩,
        fun g => by simp [probability_x], PowerSeries.ext fun k => by
          cases k <;> simp [probability_x, root_system_parameters, Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_one]⟩
    | add P Q a b =>
      obtain ⟨⟨ι, _, _, ρ₁, hp_decomp, c, g, e1, e2⟩, ι', _, _, ρ₂, h_witness_97, c', g', h_finrank_sum_eq, finrank_dual_sum⟩ := And.intro a b
      refine ⟨ι ⊕ ι', _, _, _, _, fromBlocks c 0 0 c', multiset_product_of_family hN (fun A B => fromBlocks A 0 0 B) (fun A B => fromBlocks A 0 0 B)
        ⟨fromBlocks_one, fromBlocks_zero⟩ (fun _ _ _ _ => by simp [fromBlocks_multiply]) (fun _ _ _ => by simp [fromBlocks_map])
        (fun _ => by simp [fromBlocks_smul]) (fun {R _ A B a b r s} height_zero_real u v _ _ => ?_) g g', fun g => by simp [e1, h_finrank_sum_eq, probability_x],
        by rw [map_add, e2, finrank_dual_sum]; simp [probability_x, root_system_parameters, fromBlocks_diagonal_pow]⟩
      have : r ≤ r + r + s * s := by nlinarith [mul_self_nonneg s]
      rw [← fromBlocks_one]
      rintro (i | i) (j | j)
      exacts [(u i j).trans this, by simpa using height_zero_real.trans this, by simpa using height_zero_real.trans this, (v i j).trans this]
    | mul_X P i a =>
      obtain ⟨ι, _, _, ρ₁, hp_decomp, c, g, e1, e2⟩ := a
      have k : ∀ {R : Type} [CommRing R] [Algebra ℚ_[p] R] (A : Matrix ι ι R) (B : Matrix κ κ R),
          probability_x c A * B i.1 i.2 = probability_x (c ⊗ₖ single i.1 i.2 1) (A ⊗ₖ B) := fun A B => by
        simp [probability_x, Fintype.sum_prod_type, single, ite_and, Finset.sum_mul]
      refine ⟨ι × κ, _, _, _, _, _, multiset_product_of_family hN (fun A B => A ⊗ₖ B) (fun {R _} A B => A ⊗ₖ (1 : Matrix κ κ R) + (1 : Matrix ι ι R) ⊗ₖ B)
        ⟨one_kronecker_one, by simp⟩
        mul_kronecker_mul (fun f _ _ => Matrix.ext fun _ _ => f.map_mul _ _) (fun _ => by simp [smul_kronecker, kronecker_smul])
        (fun {R _ A B a b r s} height_zero_real u v u' v' x y => ?_) g ⟨h1, h2, h3⟩, fun g => by rw [map_mul, e1, MvPolynomial.eval_X, k],
        by rw [map_mul, e2, MvPolynomial.aeval_X, k]; exact congrArg _ exponential_of_tensor_sum.symm⟩
      rw [show (A ⊗ₖ B - 1 - (a ⊗ₖ (1 : Matrix κ κ R) + (1 : Matrix ι ι R) ⊗ₖ b) : Matrix (ι × κ) (ι × κ) R) x y =
        (A - 1 - a) x.1 y.1 * (1 : Matrix κ κ R) x.2 y.2 + (1 : Matrix ι ι R) x.1 y.1 *
        (B - 1 - b) x.2 y.2 + (A - 1) x.1 y.1 * (B - 1) x.2 y.2 by
          rw [← one_kronecker_one]; simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]; ring]
      refine norm_add_le_of_le (norm_add_le_of_le ?_ ?_) (norm_mul_le_of_le (u' _ _) (v' _ _)) <;> rw [Matrix.one_apply] <;> split_ifs
      exacts [by rw [mul_one]; exact u _ _, by simpa using height_zero_real, by rw [one_mul]; exact v _ _, by simpa using height_zero_real]
  have e0 : probability_x c (root_system_parameters tiling_type) = 0 := PowerSeries.ext fun k => by
    simpa [probability_x, root_system_parameters, Finset.smul_sum, smul_comm (k.factorial : ℚ_[p])⁻¹] using congrArg ((k.factorial : ℚ_[p])⁻¹ • ·)
      (vanishing_of_matrix_power existence_of_theta nat cp existence_of_torsion_free_subalgebra n g (fun g u => (e1 g).symm.trans (z g u)) k)
  let π := Ideal.Quotient.mkₐ ℚ_[p] (Ideal.span {(PowerSeries.X : S.Λ⟦X⟧) ^ M})
  let ψ := (Polynomial.coeToPowerSeries.algHom (R := S.Λ) S.Λ).restrictScalars ℚ_[p]
  have flat_val_fn : ∀ P k, PowerSeries.coeff k (ψ P) = P.coeff k := fun P k => by simp [ψ, Polynomial.coeToPowerSeries.algHom_apply]
  refine Polynomial.X_pow_dvd_iff.2 fun k l => (flat_val_fn _ k).symm.trans (PowerSeries.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq_zero_iff_mem.1 ((MvPolynomial.comp_aeval_apply _ (π.comp ψ) Q).trans (.trans (congrArg (MvPolynomial.aeval · Q)
      (funext fun i => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (PowerSeries.X_pow_dvd_iff.2 fun k l => ?_))))
        ((MvPolynomial.comp_aeval_apply (fun i => root_system_parameters Θ i.1 i.2) π Q).symm.trans (by rw [e2, e0, map_zero])))))) k l)
  refine (map_sub _ _ _).trans (sub_eq_zero.2 ((flat_val_fn _ k).trans ?_))
  simp [root_system_parameters, Matrix.sum_apply, Polynomial.coeff_X_pow, l]

end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.G
