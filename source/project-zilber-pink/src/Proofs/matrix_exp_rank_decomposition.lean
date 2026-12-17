import Proofs.normal_basis_data

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.M
open Matrix Complex Polynomial NormedSpace
open scoped ComplexOrder
variable {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] {E : IntermediateField ℚ ℂ}

def conjugate_tau (σ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := σ.trans starRingAut
open scoped Matrix.Norms.Operator in
theorem matrix_intertwines_exp {𝕂 : Type} [RCLike 𝕂] {φ : Matrix ι μ 𝕂} {A : Matrix μ μ 𝕂} {B : Matrix ι ι 𝕂} (h : φ * A = B * φ) :
    φ * exp A = exp B * φ := by
  have p : ∀ s : ℕ, φ * A ^ s = B ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  refine ((exp_series_hasSum_exp' (𝕂 := 𝕂) A).map (Matrix.addMonoidHomMulLeft φ)
    (continuous_const.matrix_mul continuous_id)).unique (((exp_series_hasSum_exp' (𝕂 := 𝕂) B).map
      (Matrix.addMonoidHomMulRight φ) (continuous_id.matrix_mul continuous_const)).congr_fun fun s => ?_)
  simp [p]
open scoped Matrix.Norms.Operator in
theorem matrix_exp_continuous (A : Matrix μ μ ℝ) : (exp A).map ofReal = exp (A.map ofReal) :=
  map_exp ofRealHom.mapMatrix (continuous_id.matrix_map continuous_ofReal) A
theorem interpolation_on_finset {T : Type} [Fintype T] {v w : T → ℂ} (h : ∀ t u, v t = v u → w t = w u) : ∃ p : ℂ[X], ∀ t, p.eval (v t) = w t := by
  classical
  obtain ⟨f, rfl⟩ := (Function.factorsThrough_iff (f := v) w).1 h
  exact ⟨Lagrange.interpolate (Finset.univ.image v) id f, fun t => Lagrange.eval_interpolate_at_node f (Set.injOn_id _)
    (Finset.mem_image_of_mem v (Finset.mem_univ t))⟩
theorem hensel_lemma_style {R : Type} [Field R] [Algebra R ℂ] {a c : Matrix μ μ R} {p : ℂ[X]}
    (h : c.map (algebraMap R ℂ) = aeval (a.map (algebraMap R ℂ)) p) : c ∈ Algebra.adjoin R {a} := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap R ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap R ℂ).injective)
  have : c = ∑ k ∈ Finset.range (p.natDegree + 1), φ (p.coeff k) • a ^ k := Matrix.ext fun i j => by
    refine (LinearMap.congr_fun e _).symm.trans ((congrArg φ (congrFun₂ (h.trans (aeval_eq_sum_range _)) i j)).trans ?_)
    simp only [Matrix.sum_apply, map_sum, Matrix.smul_apply, ← Matrix.map_pow, map_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  exact this ▸ sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton R a) k) _
open Classical in
theorem product_sum_eval {R : Type} [Field R] (M : Matrix μ μ R) : ∃ (P Q : Matrix μ μ R) (D : μ → R), P.det ≠ 0 ∧ Q.det ≠ 0 ∧
    M = P * diagonal D * Q := by
  obtain ⟨L, L', D, h⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  exact ⟨_, _, D, by simp, by simp, h⟩
open Classical in
theorem rank_of_lu_decomposition {R : Type} [Field R] {P Q : Matrix μ μ R} (a : P.det ≠ 0) (b : Q.det ≠ 0) (D : μ → R) :
    (P * diagonal D * Q).rank = ∑ i, if D i = 0 then 0 else 1 := by
  rw [rank_mul_eq_left_of_det_ne_zero _ _ b, rank_mul_eq_right_of_det_ne_zero _ _ a, rank_diagonal, Fintype.card_subtype,
    Finset.card_filter]
  simp only [ite_not]
theorem rank_preserved_under_field_map {R S : Type} [Field R] [Field S] (f : R →+* S) (M : Matrix μ μ R) : (M.map f).rank = M.rank := by
  obtain ⟨P, Q, D, a, b, rfl⟩ := product_sum_eval M
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero f), rank_of_lu_decomposition a b, rank_of_lu_decomposition (P := P.map f) (Q := Q.map f)
    ((f.map_det P).symm.trans_ne
    ((_root_.map_ne_zero f).2 a)) ((f.map_det Q).symm.trans_ne ((_root_.map_ne_zero f).2 b))]
  exact Finset.sum_congr rfl fun i _ => by by_cases q : D i = 0 <;> simp [q]
theorem rank_of_block_diagonal_lie_representation_star {T : Type} [Fintype T] [DecidableEq T] (X : T → Matrix ι ι ℂ) : (blockDiagonal X).rank = ∑ t, (X t).rank := by
  choose P Q D a b e using fun t => product_sum_eval (X t)
  obtain rfl := funext e
  rw [blockDiagonal_mul, blockDiagonal_mul, blockDiagonal_diagonal, rank_of_lu_decomposition (by simp [Finset.prod_eq_zero_iff, a])
    (by simp [Finset.prod_eq_zero_iff, b]), Fintype.sum_prod_type_right]
  simp only [rank_of_lu_decomposition (a _) (b _)]

variable {β : Matrix ι μ ℂ} {γ : Matrix μ ι ℂ} {X X' Y : (ℂ ≃+* ℂ) → Matrix ι ι ℂ} {a c c' : Matrix μ μ ℂ} {α : ℂ}
variable (β X c) in
def Q : Prop := ∀ σ : ℂ ≃+* ℂ, β.map σ * c = X σ * β.map σ
namespace Q
theorem one_2 : Q β (fun _ => 1) 1 := fun _ => by simp
theorem integrable_zero_2 : Q β (fun _ => 0) 0 := fun _ => by simp
theorem height_sum_le_bounded_arithmetic_instances_3 {κ : Type} [Fintype κ] {X : κ → _} {c : κ → _} (h : ∀ k, Q β (X k) (c k)) (w : κ → ℂ) :
    Q β (fun σ => ∑ k, w k • X k σ) (∑ k, w k • c k) := fun σ => by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h _ σ]
theorem proportional_entries_from {c : Matrix μ μ ℚ} {X : Matrix ι ι ℂ} (h : β * c.map (Rat.cast : ℚ → ℂ) = X * β) : Q β (fun σ => X.map σ) (c.map (Rat.cast : ℚ → ℂ)) :=
  fun σ => by rw [← Matrix.map_mul, ← h, Matrix.map_mul]; exact congrArg _ (Matrix.ext fun _ _ => (map_ratCast σ _).symm)
variable (h : Q β X c)
include h
theorem congr (e : ∀ σ, X σ = X' σ) : Q β X' c := fun σ => e σ ▸ h σ
theorem smul (w : ℂ) : Q β (fun σ => w • X σ) (w • c) := fun σ => by rw [Matrix.mul_smul, h, Matrix.smul_mul]
theorem neg_2 : Q β (fun σ => -X σ) (-c) := fun σ => by rw [Matrix.mul_neg, h, Matrix.neg_mul]
theorem exp : Q β (fun σ => exp (X σ)) (exp c) := fun σ => matrix_intertwines_exp (h σ)
theorem star : Q β (fun σ => (X (conjugate_tau σ)).map star) (c.map star) := fun σ => by
  have := congrArg (·.map (starRingEnd ℂ)) (h (conjugate_tau σ))
  simp only [Matrix.map_mul] at this
  rwa [show (β.map (conjugate_tau σ)).map (starRingEnd ℂ) = β.map σ from Matrix.ext fun _ _ => star_star _] at this
variable (h' : Q β X' c')
include h'
theorem mul : Q β (fun σ => X σ * X' σ) (c * c') := fun σ => by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Matrix.mul_assoc]
theorem add : Q β (fun σ => X σ + X' σ) (c + c') := fun σ => by rw [Matrix.mul_add, h, h', Matrix.add_mul]
theorem sub_2 : Q β (fun σ => X σ - X' σ) (c - c') := fun σ => by rw [Matrix.mul_sub, h, h', Matrix.sub_mul]
omit h h' in
theorem aeval {w : (ℂ ≃+* ℂ) → ℂ} (h : Q β (fun σ => w σ • 1) c) (p : ℂ[X]) : Q β (fun σ => p.eval (w σ) • 1) (aeval c p) := by
  induction p using Polynomial.induction_on with
  | C b => simpa [Algebra.algebraMap_eq_smul_one] using one_2.smul b
  | add p q u v => simpa [add_smul] using u.add v
  | monomial n b u => simpa [pow_succ, ← mul_assoc, smul_smul, mul_comm (w _)] using u.mul h
end Q

variable {K : normal_basis_data E}
theorem normal_basis_data.relation_B_unique {t u} (h : ∀ x ∈ E, K.s t x = K.s u x) : t = u := by_contra fun d => by
  simpa [d, h _ (K.mem _).1, K.is_unit_det_of_is_unit] using K.is_unit_det_of_is_unit t u
variable (K β γ) in
structure period_domain_seminorm_axiom_bundle : Prop where
  graded_alg_hom_iterated : ∀ p q, β p q ∈ E
  entropy_bound_m : ∀ p q, γ p q ∈ E
  f_preserves_bound : ∀ t u, β.map (K.s t) * γ.map (K.s u) = if t = u then 1 else 0
  gb : ∑ t, (γ * β).map (K.s t) = 1
variable (K β Y) in
def neighborhood_structure : Matrix μ μ ℂ := ∑ t, (β.map (K.s t))ᴴ * Y (K.s t) * β.map (K.s t)
theorem descent_quadratic_form_mul (h : Q β X c) (h' : Q β X' c') : c'ᵀ * neighborhood_structure β Y K * c = neighborhood_structure β (fun σ => (X' (conjugate_tau σ))ᵀ * Y σ * X σ) K := by
  simp only [neighborhood_structure, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, h _]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc _ (X' _)ᵀ]
  exact congrArg (· * _) ((transpose_mul _ _).symm.trans ((congrArg transpose (h' (conjugate_tau _))).trans (transpose_mul _ _)))
theorem descent_quadratic_form_add : neighborhood_structure β X K + neighborhood_structure β X' K = neighborhood_structure β (fun σ => X σ + X' σ) K := by
  simp only [neighborhood_structure, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
theorem descent_quadratic_form_hermitian : (neighborhood_structure β X K)ᴴ = neighborhood_structure β (fun σ => (X σ)ᴴ) K := by
  simp only [neighborhood_structure, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
theorem descent_quadratic_form_anticommutator (h : Q β X c) (e : ∀ σ, (X (conjugate_tau σ))ᵀ * Y σ + Y σ * X σ = 0) : cᵀ * neighborhood_structure β Y K + neighborhood_structure β Y K * c = 0 := by
  have a := descent_quadratic_form_mul (Y := Y) (K := K) Q.one_2 h
  have b := descent_quadratic_form_mul (Y := Y) (K := K) h Q.one_2
  simp only [mul_one, transpose_one, one_mul] at a b
  rw [a, b, descent_quadratic_form_add]
  simp [e, neighborhood_structure]
theorem map_eq_on_E {a b : Type} {M : Matrix a b ℂ} (m : ∀ p q, M p q ∈ E) {σ τ : ℂ ≃+* ℂ} (h : ∀ x ∈ E, σ x = τ x) : M.map σ = M.map τ :=
  Matrix.ext fun p q => h _ (m p q)
theorem matrix_product_in_E {a b d : Type} [Fintype b] {M : Matrix a b ℂ} {N : Matrix b d ℂ} (m : ∀ p q, M p q ∈ E) (n : ∀ p q, N p q ∈ E) (p q) :
    (M * N) p q ∈ E := sum_mem fun _ _ => mul_mem (m _ _) (n _ _)
theorem normal_basis_data.galois_sum_is_rational {a b : Type} {M : Matrix a b ℂ} (m : ∀ p q, M p q ∈ E) :
    ∃ c : Matrix a b ℚ, c.map (Rat.cast : ℚ → ℂ) = ∑ t, M.map (K.s t) := by
  choose c h using fun p q => K.rat _ (m p q)
  exact ⟨of c, Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact (h p q).symm⟩
namespace period_domain_seminorm_axiom_bundle
variable (f : period_domain_seminorm_axiom_bundle β γ K)
include f
theorem one_2 (σ : ℂ ≃+* ℂ) : β.map σ * γ.map σ = 1 := by
  obtain ⟨t, a⟩ := K.block_to_move_alt σ
  rw [map_eq_on_E f.graded_alg_hom_iterated a, map_eq_on_E f.entropy_bound_m a, f.f_preserves_bound, if_pos rfl]
theorem fromBlocks_2 (h : Q β X c) (σ) : X σ = β.map σ * c * γ.map σ := by rw [h, Matrix.mul_assoc, f.one_2, mul_one]
theorem eq (h : Q β X c) : c = ∑ t, γ.map (K.s t) * X (K.s t) * β.map (K.s t) := by
  simp only [Matrix.mul_assoc, ← h _]
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul, ← Finset.sum_mul, f.gb, one_mul]
theorem ext (h : Q β X c) (h' : Q β X' c') (e : ∀ σ, X σ = X' σ) : c = c' := (f.eq (h.congr e)).trans (f.eq h').symm
theorem ext' (h : Q β X c) (h' : Q β X' c') (e : ∀ t, X (K.s t) = X' (K.s t)) : c = c' := by
  simp only [f.eq h, f.eq h', e]
theorem inj (h : Q β X c) (h' : Q β X' c') (e : c = c') (σ) : X σ = X' σ := by rw [f.fromBlocks_2 h, f.fromBlocks_2 h', e]
theorem jac_times_prod (W : Fin K.d → Matrix ι ι ℂ) (t) :
    β.map (K.s t) * ∑ u, γ.map (K.s u) * W u * β.map (K.s u) = W t * β.map (K.s t) := by
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc, f.f_preserves_bound]
  rw [Finset.sum_eq_single t (fun u _ d => by simp [d.symm]) (by simp), if_pos rfl, one_mul]
theorem mk' (h : ∀ t, ∃ W : Matrix ι ι ℂ, β.map (K.s t) * c = W * β.map (K.s t)) : Q β (fun σ => β.map σ * c * γ.map σ) c :=
  fun σ => by
    obtain ⟨t, a⟩ := K.block_to_move_alt σ
    obtain ⟨W, e⟩ := h t
    simp only [map_eq_on_E f.graded_alg_hom_iterated a, map_eq_on_E f.entropy_bound_m a, e, Matrix.mul_assoc W, f.one_2, Matrix.mul_one]
theorem exists_extending (W : Fin K.d → Matrix ι ι ℂ) : ∃ c X, Q β X c ∧ ∀ t, X (K.s t) = W t :=
  ⟨_, _, f.mk' fun t => ⟨_, f.jac_times_prod W t⟩, fun t => by simp only [f.jac_times_prod, Matrix.mul_assoc (W t), f.one_2, mul_one]⟩
theorem ex (e : ∀ σ τ, (∀ x ∈ E, σ x = τ x) → X σ = X τ) : Q β X (∑ u, γ.map (K.s u) * X (K.s u) * β.map (K.s u)) := fun σ => by
  obtain ⟨t, a⟩ := K.block_to_move_alt σ
  rw [map_eq_on_E f.graded_alg_hom_iterated a, e _ _ a, f.jac_times_prod fun u => X (K.s u)]
theorem exists_real_coefficient (e : ∀ σ τ, (∀ x ∈ E, σ x = τ x) → X σ = X τ) (s : ∀ σ, (X (conjugate_tau σ)).map star = X σ) :
    ∃ c : Matrix μ μ ℝ, Q β X (c.map ofReal) :=
  ⟨_, (Matrix.ext fun p q => (conj_eq_iff_re.1 (congrFun₂ (f.ext (f.ex e).star (f.ex e) s) p q)).symm :
    _ = (Matrix.map _ re).map ofReal) ▸ f.ex e⟩
theorem exists_rational_commutant {X : Matrix ι ι ℂ} (m : ∀ p q, X p q ∈ E) : ∃ c : Matrix μ μ ℚ, β * c.map (Rat.cast : ℚ → ℂ) = X * β := by
  obtain ⟨c, h⟩ := K.galois_sum_is_rational (matrix_product_in_E (matrix_product_in_E f.entropy_bound_m m) f.graded_alg_hom_iterated)
  simp only [Matrix.map_mul] at h
  exact ⟨c, h ▸ f.ex (X := fun σ => X.map σ) (fun _ _ => map_eq_on_E m) (RingEquiv.refl ℂ)⟩
theorem trace (h : Q β X c) : c.trace = ∑ t, (X (K.s t)).trace := by
  rw [f.eq h, trace_sum]
  simp only [trace_mul_comm _ (β.map _), ← Matrix.mul_assoc, f.one_2, one_mul]
theorem matrix_full_rank (h : Q β X c) : c.rank = ∑ t, (X (K.s t)).rank := by
  let B : Matrix (ι × Fin K.d) μ ℂ := of fun p q => K.s p.2 (β p.1 q)
  let Γ : Matrix μ (ι × Fin K.d) ℂ := of fun q p => K.s p.2 (γ q p.1)
  have a : B * c = (blockDiagonal fun t => X (K.s t)) * B := Matrix.ext fun p q => (congrFun₂ (h (K.s p.2)) p.1 q).trans (by
    simp [B, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type])
  have b : B * Γ = 1 := Matrix.ext fun p q => (congrFun₂ (f.f_preserves_bound p.2 q.2) p.1 q.1).trans (by
    split_ifs with d <;> simp [one_apply, Prod.ext_iff, d])
  have d : Γ * B = 1 := Eq.trans (Matrix.ext fun p q => by
    simp [B, Γ, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]) f.gb
  rw [← rank_of_block_diagonal_lie_representation_star]
  refine le_antisymm ?_ ?_
  · rw [← one_mul c, ← d, Matrix.mul_assoc, a]; exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
  · rw [← mul_one (blockDiagonal _), ← b, ← Matrix.mul_assoc, ← a]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
theorem conjugate_embedding_identity (t) : (γ.map (K.s t))ᴴ * neighborhood_structure β Y K * γ.map (K.s t) = Y (K.s t) := by
  simp only [neighborhood_structure, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, f.f_preserves_bound]
  rw [Finset.sum_eq_single t (fun u _ d => by simp [d]) (by simp), if_pos rfl, mul_one, ← Matrix.mul_assoc, ← conjTranspose_mul,
    f.one_2, conjTranspose_one, one_mul]
theorem inverse_product_galois_spectral_extension (e : ∀ σ, X σ * Y σ = 1) : (∑ t, γ.map (K.s t) * X (K.s t) * (γ.map (K.s t))ᴴ) * neighborhood_structure β Y K = 1 := by
  rw [← f.gb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [neighborhood_structure, Matrix.mul_sum, Matrix.mul_assoc, ← Matrix.mul_assoc (γ.map _)ᴴ, ← conjTranspose_mul, f.f_preserves_bound]
  rw [Finset.sum_eq_single t (fun u _ d => by simp [d]) (by simp), if_pos rfl, conjTranspose_one, Matrix.one_mul,
    ← Matrix.mul_assoc (X _), e, Matrix.one_mul, Matrix.map_mul]
theorem positive_definiteness {M : Matrix μ μ ℝ} {y : (ℂ ≃+* ℂ) → ι → ℂ} (e : M.map ofReal = neighborhood_structure β (fun σ => diagonal (y σ)) K) {v : μ → ℝ}
    (z : v ≠ 0) (p : ∀ (σ : ℂ ≃+* ℂ) p, (β.map σ *ᵥ (ofReal ∘ v)) p ≠ 0 → 0 < (y σ p).re) : 0 < v ⬝ᵥ M *ᵥ v := by
  have a : v ⬝ᵥ M *ᵥ v = (star (ofReal ∘ v) ⬝ᵥ M.map ofReal *ᵥ (ofReal ∘ v)).re := by simp [dotProduct, mulVec]
  obtain ⟨t, u⟩ : ∃ t, β.map (K.s t) *ᵥ (ofReal ∘ v) ≠ 0 := not_forall.1 fun u => z (funext fun i => ofReal_eq_zero.1 (by
    simpa [sum_mulVec, ← mulVec_mulVec, u] using (congrFun (congrArg (· *ᵥ (ofReal ∘ v)) f.gb) i).symm))
  obtain ⟨q, u⟩ := Function.ne_iff.1 u
  simp only [a, e, neighborhood_structure, sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_mulVec _ (β.map _)ᴴ, ← star_mulVec, re_sum]
  have k : ∀ (w d : ι → ℂ), (star w ⬝ᵥ diagonal d *ᵥ w).re = ∑ p, normSq (w p) * (d p).re := fun w d => by
    simp only [dotProduct, mulVec_diagonal, re_sum, Pi.star_apply, star_def, mul_left_comm, ← normSq_eq_conj_mul_self]
    simp [mul_comm]
  have n : ∀ t q, 0 ≤ normSq ((β.map (K.s t) *ᵥ (ofReal ∘ v)) q) * (y (K.s t) q).re := fun t q =>
    (eq_or_ne _ 0).elim (fun d => by rw [d]; simp) fun d => mul_nonneg (normSq_nonneg _) (p _ q d).le
  simp only [k]
  exact Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun q _ => n t q) ⟨t, Finset.mem_univ t, Finset.sum_pos' (fun q _ => n t q)
    ⟨q, Finset.mem_univ q, mul_pos (normSq_pos.2 u) (p _ q u)⟩⟩
variable (pr : ∀ σ τ : ℂ ≃+* ℂ, σ α = τ α → ∀ x ∈ E, σ x = τ x) (semiconj_map : Q β (fun σ => σ α • 1) a)
include pr semiconj_map
theorem mapped_G_satisfies_condition (e : c * a = a * c) : Q β (fun σ => β.map σ * c * γ.map σ) c := f.mk' fun t => ⟨_, by
  have g : ∀ u, a * γ.map (K.s u) = K.s u α • γ.map (K.s u) := fun u => by
    simp only [f.eq semiconj_map, Matrix.sum_mul, Matrix.mul_assoc, f.f_preserves_bound]
    rw [Finset.sum_eq_single u (fun u _ d => by simp [d]) (by simp)]; simp
  rw [← Matrix.mul_one (_ * c), ← f.gb, Matrix.mul_sum, Finset.sum_eq_single t (fun u _ d => ?_) (by simp), Matrix.map_mul,
    ← Matrix.mul_assoc]
  have := congrArg (β.map (K.s t) * · * γ.map (K.s u)) e
  simp only [Matrix.mul_assoc, g] at this
  simp only [← Matrix.mul_assoc, semiconj_map _, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul] at this
  rw [Matrix.map_mul, ← Matrix.mul_assoc, by_contra fun n => d (normal_basis_data.relation_B_unique (pr _ _ (smul_left_injective ℂ n this))), Matrix.zero_mul]⟩
theorem poly_eval_comp (h : Q β X c) (e : ∀ t, ∃ w : ℂ, X (K.s t) = w • 1) : ∃ p : ℂ[X], c = aeval a p := by
  choose w e using e
  obtain ⟨p, k⟩ := interpolation_on_finset (v := fun t => K.s t α) (w := w) fun t u d => congrArg w (normal_basis_data.relation_B_unique (pr _ _ d))
  exact ⟨p, f.ext' h (semiconj_map.aeval p) fun t => by rw [e, k]⟩
end period_domain_seminorm_axiom_bundle
theorem existence_of_transformed_point (K : normal_basis_data E) (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ (m : ℕ) (β : Matrix ι (Fin m) ℂ), ∃ γ, period_domain_seminorm_axiom_bundle β γ K := by
  let o := (Fintype.equivFin (ι × Fin K.d)).symm
  refine ⟨_, of fun p j => if p = (o j).1 then K.a (o j).2 else 0, of fun j p => if p = (o j).1 then K.b (o j).2 else 0,
    fun p j => ?_, fun j p => ?_, fun t u => Matrix.ext fun p q => (o.sum_comp fun j => K.s t (if p = j.1 then K.a j.2 else 0) *
      K.s u (if q = j.1 then K.b j.2 else 0)).trans ?_, Matrix.ext fun j l => ?_⟩
  · rw [of_apply]; split_ifs; exacts [(K.mem _).1, zero_mem _]
  · rw [of_apply]; split_ifs; exacts [(K.mem _).2, zero_mem _]
  · by_cases d : q = p <;> simp [Fintype.sum_prod_type_right, apply_ite (K.s _), d, K.is_unit_det_of_is_unit] <;> split_ifs <;>
      simp_all [one_apply]
  · rw [one_apply, if_congr (o.apply_eq_iff_eq.symm.trans Prod.ext_iff) rfl rfl]
    by_cases d : (o l).1 = (o j).1 <;> simp [Matrix.sum_apply, mul_apply, apply_ite (K.s _), d, K.du, @eq_comm _ (o j).1 (o l).1]
theorem algebraic_fixed_point (K : normal_basis_data E) (upper_triangular_forces_zero_column : ∃ a ∈ E, a.im ≠ 0) (s : ∀ a ∈ E, star a ∈ E) :
    ∃ α ∈ E, star α = -α ∧ ∀ σ τ : ℂ ≃+* ℂ, σ α = τ α → ∀ x ∈ E, σ x = τ x := by
  obtain ⟨b, m, n⟩ := upper_triangular_forces_zero_column
  let ℓ := fun t => (K.s t).toRingHom.toRatAlgHom.toLinearMap ∘ₗ (1 - (starRingEnd ℂ).toRatAlgHom.toLinearMap) ∘ₗ E.val.toLinearMap
  obtain ⟨x, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun p : {p : Fin K.d × Fin K.d // p.1 ≠ p.2} =>
    LinearMap.eqLocus (ℓ p.1.1) (ℓ p.1.2)) fun ⟨⟨t, u⟩, d⟩ q => d (normal_basis_data.relation_B_unique fun x k => by
      have e : ∀ x ∈ E, K.s t (x - star x) = K.s u (x - star x) := fun x k => q.ge (Submodule.mem_top (x := ⟨x, k⟩))
      have z : K.s u (b - star b) ≠ 0 := (_root_.map_ne_zero _).2 fun z => n (conj_eq_iff_im.1 (sub_eq_zero.1 z).symm)
      have e1 := e _ (mul_mem m (add_mem k (s x k)))
      rw [star_mul', star_add, star_star, add_comm (star x), ← sub_mul, map_mul, map_mul, e b m, map_add, map_add] at e1
      have e2 := e x k
      rw [map_sub, map_sub] at e2
      linear_combination (mul_left_cancel₀ z e1 + e2) / 2)
  have k := sub_mem x.2 (s _ x.2)
  refine ⟨_, k, by simp, fun σ τ e y l => ?_⟩
  obtain ⟨t, a⟩ := K.block_to_move_alt σ
  obtain ⟨u, b⟩ := K.block_to_move_alt τ
  obtain rfl : t = u := by_contra fun d => h ⟨(t, u), d⟩ ((a _ k).symm.trans (e.trans (b _ k)))
  rw [a y l, b y l]
end almost_complex_lattice_automorphic.LT.M
