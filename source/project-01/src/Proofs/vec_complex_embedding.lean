import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.gauss_sum_quadratic_forms
import Proofs.theta_function_lattice_4

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K vanishing_ideal_cone_geometry Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : field_structure_def} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ axiom_bundle.valuation_ring_structure B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}

theorem matrix_vec_dot_transpose {k : Type} [CommRing k] (A : Matrix (Fin g) (Fin g) k) (u v : Fin g → k) :
    A *ᵥ u ⬝ᵥ v = u ⬝ᵥ Aᵀ *ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem bilinear_form_shift_identity_theta_function_analytic_lattice {m : ℕ} {r : ℂ} (F : Matrix (Fin g) (Fin g) ℂ)
    (A A' : Fin m → Matrix (Fin g) (Fin g) ℂ)
    (h : ∀ i u v, A i *ᵥ u ⬝ᵥ F *ᵥ v = u ⬝ᵥ F *ᵥ A' i *ᵥ v)
    (h' : ∀ v, ∑ i, A' i *ᵥ A' i *ᵥ v = (2 * r) • v) {u v : Fin m → Fin g → ℂ} {μ η : Fin g → ℂ}
    (hu : r • μ = ∑ i, A i *ᵥ u i) (ratio_le_sum_cross : r • η = ∑ i, A' i *ᵥ v i) :
    ∑ i, (u i - A i *ᵥ μ) ⬝ᵥ F *ᵥ (v i - A' i *ᵥ η) = ∑ i, u i ⬝ᵥ F *ᵥ v i := by
  have e₁ : ∑ i, u i ⬝ᵥ F *ᵥ A' i *ᵥ η = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [← h]
    rw [← sum_dotProduct, ← hu, smul_dotProduct, smul_eq_mul]
  have e₂ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ v i = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, ← ratio_le_sum_cross, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have e₃ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ A' i *ᵥ η = 2 * r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, h', mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib, e₁, e₂, e₃]
  ring

noncomputable def rat_vec_to_complex : (Fin g → ℚ) →+ Fin g → ℂ := (Rat.castHom ℂ).toAddMonoidHom.compLeft _

def int_vec_to_complex : (Fin g → ℤ) →+ Fin g → ℂ := (Int.castRingHom ℂ).toAddMonoidHom.compLeft _

theorem rat_vec_to_complex_apply (u : Fin g → ℚ) (i) : rat_vec_to_complex u i = u i := rfl

theorem int_vec_to_complex_apply (u : Fin g → ℤ) (i) : int_vec_to_complex u i = u i := rfl

theorem rat_vec_to_complex_commutes_matvec (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℚ) :
    rat_vec_to_complex (A.map (↑) *ᵥ u) = A.map (↑) *ᵥ rat_vec_to_complex u := by
  funext i
  simp [rat_vec_to_complex_apply, mulVec, dotProduct]

theorem int_vec_to_complex_commutes_matvec (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℤ) :
    int_vec_to_complex (A *ᵥ u) = A.map (↑) *ᵥ int_vec_to_complex u := by
  funext i
  simp [int_vec_to_complex_apply, mulVec, dotProduct]

theorem theta_series_product_identity (h : symmetric_positive_definite_imaginary Ω) {r m : ℕ} (hr : r ≠ 0) (S : Fin m → Matrix (Fin g) (Fin g) ℤ)
    (hS : ∑ i, S i * S i = (2 * r : ℤ) • 1)
    (double_commutator_map : ∀ i, Ω * (S i).map (↑) = (S i)ᵀ.map (↑) * Ω) (a : Fin m → pair_of_rational_vectors (Fin g)) (τ : pair_of_rational_vectors (Fin g))
    (hτ : r • τ = ∑ i, real_span_lie (S i) (a i)) :
    r ^ Fintype.card (Fin g) * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i - real_span_lie (S i) τ)) =
      ∑ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r, ex (cross_term_matrix (project_to_tail b) (r • τ) : ℚ) * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i + real_span_lie (S i) (project_to_tail b))) := by
  have := NeZero.mk hr
  have poly_f : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  let A : Fin m → Matrix (Fin g) (Fin g) ℂ := fun i => (S i).map (↑)
  have tale_point_data : ∀ i, (S i)ᵀ.map (↑) = (A i)ᵀ := fun _ => rfl
  have sc_from_ack_two : ∑ i, A i * A i = (2 * r : ℂ) • 1 := by
    have := congrArg (Int.castRingHom ℂ).mapMatrix hS
    rw [map_sum, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ] at this
    simp only [map_mul] at this
    exact_mod_cast this
  have s₁ : ∀ v, ∑ i, A i *ᵥ A i *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, sc_from_ack_two, smul_mulVec, one_mulVec]
  have s₂ : ∀ v, ∑ i, (A i)ᵀ *ᵥ (A i)ᵀ *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec, ← transpose_mul]
    rw [← sum_mulVec, ← transpose_sum, sc_from_ack_two, transpose_smul, transpose_one, smul_mulVec, one_mulVec]
  have s₃ : ∀ v, ∑ i, S i *ᵥ S i *ᵥ v = (2 * r : ℤ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, hS, smul_mulVec, one_mulVec]
  have greedy_orthogonal_outside : ∀ {u y x : Fin m → Fin g → ℂ} {μ η ξ : Fin g → ℂ}, (r : ℂ) • μ = ∑ i, A i *ᵥ u i →
      (r : ℂ) • η = ∑ i, (A i)ᵀ *ᵥ y i → (r : ℂ) • ξ = ∑ i, A i *ᵥ x i →
      ∑ i, gauss_sum_quadratic_forms.function_pullback_morphism Ω (u i - A i *ᵥ μ) (y i - (A i)ᵀ *ᵥ η) (x i - A i *ᵥ ξ) =
        ∑ i, gauss_sum_quadratic_forms.function_pullback_morphism Ω (u i) (y i) (x i) := fun hu hy hx => by
    have o₁ := bilinear_form_shift_identity_theta_function_analytic_lattice Ω A A (fun i u v => by
      rw [matrix_vec_dot_transpose, mulVec_mulVec, mulVec_mulVec, double_commutator_map]; rfl) s₁ hu hu
    have o := fun {u μ} hu => bilinear_form_shift_identity_theta_function_analytic_lattice 1 A (fun i => (A i)ᵀ) (fun i u v => by
      rw [matrix_vec_dot_transpose, one_mulVec, one_mulVec]) s₂ (u := u) (μ := μ) hu hy
    simp only [one_mulVec] at o
    simp only [gauss_sum_quadratic_forms.function_pullback_morphism, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, o₁,
      o hu, o hx]
  let x : Fin m → Fin g → ℂ := fun i => rat_vec_to_complex (a i).1
  let y : Fin m → Fin g → ℂ := fun i => rat_vec_to_complex (a i).2
  have hx : (r : ℂ) • rat_vec_to_complex τ.1 = ∑ i, A i *ᵥ x i := by
    have := congrArg (fun z => rat_vec_to_complex z.1) hτ
    simpa only [Prod.smul_fst, Prod.fst_sum, map_nsmul, map_sum, real_span_lie, rat_vec_to_complex_commutes_matvec,
      ← Nat.cast_smul_eq_nsmul ℂ] using this
  have hy : (r : ℂ) • rat_vec_to_complex τ.2 = ∑ i, (A i)ᵀ *ᵥ y i := by
    have := congrArg (fun z => rat_vec_to_complex z.2) hτ
    simp only [Prod.smul_snd, Prod.snd_sum, map_nsmul, map_sum, real_span_lie, rat_vec_to_complex_commutes_matvec,
      ← Nat.cast_smul_eq_nsmul ℂ] at this
    exact this
  let G : (Fin m → Fin g → ℂ) → ℂ := fun d => ex (∑ i, gauss_sum_quadratic_forms.function_pullback_morphism Ω (d i + x i) (y i) (x i))
  let W : (Fin m → Fin g → ℤ) → Fin g → ℤ := fun L => ∑ i, S i *ᵥ L i
  have hW : ∀ L, int_vec_to_complex (W L) = ∑ i, A i *ᵥ int_vec_to_complex (L i) := fun L => by
    simp only [W, map_sum, int_vec_to_complex_commutes_matvec, A]
  have pt : ∀ a : Fin m → pair_of_rational_vectors (Fin g), HasSum (fun L : Fin m → Fin g → ℤ =>
      ex (∑ i, gauss_sum_quadratic_forms.function_pullback_morphism Ω (int_vec_to_complex (L i) + rat_vec_to_complex (a i).1) (rat_vec_to_complex (a i).2) (rat_vec_to_complex (a i).1)))
      (∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i))) := gauss_sum_quadratic_forms.has_sum_exponential_quadratic h
  have lhs : HasSum (fun L : Fin m → Fin g → ℤ =>
      G fun i => int_vec_to_complex (L i) - A i *ᵥ (r : ℂ)⁻¹ • int_vec_to_complex (W L))
      (∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i - real_span_lie (S i) τ))) := by
    refine (pt fun i => a i - real_span_lie (S i) τ).congr_fun fun L => congrArg ex ?_
    rw [← greedy_orthogonal_outside (μ := rat_vec_to_complex τ.1 - (r : ℂ)⁻¹ • int_vec_to_complex (W L)) ?_ hy hx]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.fst_sub, Prod.snd_sub, map_sub, real_span_lie, rat_vec_to_complex_commutes_matvec, mulVec_sub]
      congr 1
      simp only [x, A]
      abel
    · simp only [mulVec_add, mulVec_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, s₁, ← hx,
        ← hW, smul_sub, smul_smul]
      rw [mul_inv_cancel₀ poly_f, mul_assoc, mul_inv_cancel₀ poly_f]
      module
  let β : (Fin g → Fin r) → Fin g → ℂ := fun b j => (b j : ℕ) / r
  have rhs : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r, HasSum (fun K : Fin m → Fin g → ℤ =>
      ex (∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i => int_vec_to_complex (K i) + A i *ᵥ β b.1)
      (ex (cross_term_matrix (project_to_tail b) (r • τ) : ℚ) * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i + real_span_lie (S i) (project_to_tail b)))) := fun b => by
    refine ((pt fun i => a i + real_span_lie (S i) (project_to_tail b)).mul_left _).congr_fun fun K => ?_
    rw [← complex_exp_add_complex_exponential_fundamentals, ← complex_exp_add_complex_exponential_fundamentals]
    congr 1
    have b₁ : rat_vec_to_complex (project_to_tail b).1 = β b.1 := funext fun j => by simp [rat_vec_to_complex_apply, project_to_tail, β]
    have b₂ : rat_vec_to_complex (project_to_tail b).2 = β b.2 := funext fun j => by simp [rat_vec_to_complex_apply, project_to_tail, β]
    have c₁ : ∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ) =
        2 * (int_vec_to_complex (W K) ⬝ᵥ β b.2 + r * β b.1 ⬝ᵥ β b.2) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, β, int_vec_to_complex_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      field_simp
    have c₂ : ((cross_term_matrix (project_to_tail b) (r • τ) : ℚ) : ℂ) =
        r * β b.1 ⬝ᵥ rat_vec_to_complex τ.2 - r * rat_vec_to_complex τ.1 ⬝ᵥ β b.2 := by
      rw [← b₁, ← b₂]
      simp only [cross_term_matrix, dotProduct, Finset.mul_sum, rat_vec_to_complex_apply, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply]
      simp only [nsmul_eq_mul]
      push_cast
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    have e₁ : ∑ i, x i ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = r * rat_vec_to_complex τ.1 ⬝ᵥ β b.2 := by
      simp only [← matrix_vec_dot_transpose]
      rw [← sum_dotProduct, ← hx, smul_dotProduct, smul_eq_mul]
    have e₂ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ y i = r * β b.1 ⬝ᵥ rat_vec_to_complex τ.2 := by
      simp only [matrix_vec_dot_transpose]
      rw [← dotProduct_sum, ← hy, dotProduct_smul, smul_eq_mul]
    have e₃ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = 2 * r * β b.1 ⬝ᵥ β b.2 := by
      simp only [matrix_vec_dot_transpose]
      rw [← dotProduct_sum, s₂, dotProduct_smul, smul_eq_mul]
    have e₄ : ∑ i, int_vec_to_complex (K i) ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = int_vec_to_complex (W K) ⬝ᵥ β b.2 := by
      simp only [← matrix_vec_dot_transpose]
      rw [← sum_dotProduct, ← hW]
    simp only [Prod.fst_add, Prod.snd_add, map_add, real_span_lie, rat_vec_to_complex_commutes_matvec, b₁, b₂, c₁, c₂, tale_point_data]
    change _ = _ + ∑ i, gauss_sum_quadratic_forms.function_pullback_morphism Ω (int_vec_to_complex (K i) + (x i + A i *ᵥ β b.1)) (y i + (A i)ᵀ *ᵥ β b.2)
      (x i + A i *ᵥ β b.1)
    simp only [show ∀ i, int_vec_to_complex (K i) + (x i + A i *ᵥ β b.1) = int_vec_to_complex (K i) + A i *ᵥ β b.1 + x i from
      fun i => by abel, gauss_sum_quadratic_forms.function_pullback_morphism, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    generalize (∑ i : Fin m, (_ : Fin g → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [add_dotProduct, dotProduct_add, ← Finset.mul_sum, Finset.sum_add_distrib,
      e₁, e₂, e₃, e₄]
    ring
  let w : (Fin m → Fin g → ℤ) → Fin g → Fin r := fun L j =>
    ⟨((-W L j) % r).toNat, by
      have := Int.emod_lt_of_pos (-W L j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-W L j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  have h_cubic_bound_15 : ∀ L v j, W (fun i => L i + S i *ᵥ v) j = W L j + 2 * r * v j := fun L v j => by
    simp only [W, mulVec_add, Finset.sum_add_distrib, s₃]
    rfl
  let J : (Fin m → Fin g → ℤ) → (Fin g → Fin r) × (Fin m → Fin g → ℤ) := fun L =>
    (w L, fun i => L i + S i *ᵥ fun j => (-W L j) / r)
  have h_sum_identity : ∀ L j, W (J L).2 j + (J L).1 j = r * ((-W L j) / r) := fun L j => by
    simp only [J, hw, h_cubic_bound_15]
    linear_combination Int.emod_add_mul_ediv (-W L j) r
  have inj : Function.Injective J := fun L L' e => funext fun i => by
    have a : (fun j => (-W L j) / r) = fun j => (-W L' j) / r := funext fun j => by
      have a := h_sum_identity L j
      rw [e, h_sum_identity, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
      exact a.symm
    have := congrFun (congrArg Prod.snd e) i
    simp only [J, a] at this
    exact add_right_cancel this
  let F : (Fin g → Fin r) × (Fin m → Fin g → ℤ) → ℂ := fun t => ∑ b : Fin g → Fin r,
    ex (∑ j, 2 * ((W t.2 j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i => int_vec_to_complex (t.2 i) + A i *ᵥ β t.1
  have tot : HasSum F (r ^ Fintype.card (Fin g) * ∏ i, relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i - real_span_lie (S i) τ))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, gauss_sum_quadratic_forms.gauss_sum_vanishing_gauss_sum_quadratic_forms hr]
      rw [if_neg fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -W (fun i => t.2 i + S i *ᵥ (-u)) j = t.1 j + r * u j := fun j => by
        rw [h_cubic_bound_15, Pi.neg_apply]
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i => t.2 i + S i *ᵥ (-u),
        Prod.ext (funext fun j => Fin.ext (Nat.cast_injective (R := ℤ) ?_)) (funext fun i => ?_)⟩
      · refine (hw _ j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · have : (fun j => -W (fun i => t.2 i + S i *ᵥ (-u)) j / r) = u := funext fun j => by
          rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add]
        simp only [J, this]
        rw [mulVec_neg, neg_add_cancel_right]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, gauss_sum_quadratic_forms.gauss_sum_vanishing_gauss_sum_quadratic_forms hr]
      rw [if_pos fun j => ⟨_, h_sum_identity L j⟩]
      congr 2
      funext i
      simp only [J, map_add, int_vec_to_complex_commutes_matvec]
      rw [add_assoc, ← mulVec_add, sub_eq_add_neg, ← mulVec_neg]
      congr 2
      funext j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-W L j) r)
      rw [← hw] at this
      simp only [β, int_vec_to_complex_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

theorem identity_matrix_action_theta_function_analytic_lattice (a : pair_of_rational_vectors (Fin g)) : real_span_lie 1 a = a := by
  simp [real_span_lie]

end group_action_lifting.T
