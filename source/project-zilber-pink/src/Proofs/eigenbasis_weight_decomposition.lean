import Proofs.spectral_valuation_conditions
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.fixed_weight_structure
open Matrix Complex almost_complex_lattice_automorphic.L

section
variable {ι : Type} {n : ℕ} (e : Module.Basis ι ℂ (vec_2 n ℂ)) {A : sq_matrix n ℂ} {d : ι → ℂ} {w : vec_2 n ℂ} {μ : ℂ} {j k : ι}
theorem span_covers_top (h : ∀ i, A *ᵥ e i = d i • e i) (w : vec_2 n ℂ) (k : ι) : e.repr (A *ᵥ w) k = d k * e.repr w k :=
  LinearMap.congr_fun (e.ext (f₁ := e.coord k ∘ₗ A.mulVecLin) (f₂ := d k • e.coord k) fun i => by
    classical
    simp only [LinearMap.comp_apply, mulVecLin_apply, h, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with q <;> simp [q]) w
theorem eigenvector_coord_zero (h : ∀ i, A *ᵥ e i = d i • e i) (q : A *ᵥ w = μ • w) (n : d k ≠ μ) : e.repr w k = 0 := by
  have := span_covers_top e h w k
  rw [q, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n.symm
theorem one_2 (h : ∀ k, k ≠ j → e.repr w k = 0) : w = e.repr w j • e j := e.repr.injective (Finsupp.ext fun k => by
  classical
  rw [map_smul, Finsupp.smul_apply, e.repr_self, Finsupp.single_apply]
  split_ifs with q
  · simp [q]
  · simp [h k (Ne.symm q)])
theorem eigenvector_separation {B : sq_matrix n ℂ} (h : ∀ i, A *ᵥ e i = B *ᵥ e i) : A = B :=
  ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := A.mulVecLin) (f₂ := B.mulVecLin) h))
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {r : ℕ} {e : Module.Basis (Fin r × Fin 3) ℂ (vec_2 D.n ℂ)} {σ τ : Fin r} {w : vec_2 D.n ℂ}
def wt (σ : Fin r) (i : Fin r × Fin 3) : ℂ := if σ = i.1 then 1 - (i.2.1 : ℂ) else 0
theorem wt_eq (σ : Fin r) (a : Fin 3) : wt σ (σ, a) = 1 - (a.1 : ℂ) := if_pos rfl
theorem wt_vanishes_off_diagonal {i : Fin r × Fin 3} (h : σ ≠ i.1) : wt σ i = 0 := if_neg h
theorem nz {a : Fin 3} (n : a ≠ 1) : 1 - (a.1 : ℂ) ≠ 0 := fun z => n (Fin.ext (Nat.cast_eq_one.1 (sub_eq_zero.1 z).symm))
def commutator_x (c : ℂ) (p q : Fin 3 → ℂ) : Fin 3 → ℂ := ![p 1 * q 0 - p 0 * q 1, c * (p 0 * q 2 - p 2 * q 0), p 2 * q 1 - p 1 * q 2]
variable (e) in
def descent_approximation_framework : Prop := ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = wt σ i • e i
variable (e) in
def fin_enum_to_poly_ring (σ : Fin r) (p : Fin 3 → ℂ) : vec_2 D.n ℂ := p 0 • e (σ, 0) + p 1 • e (σ, 1) + p 2 • e (σ, 2)
theorem existence_of_valid_Q_relation_factorization_and_transfer_3 (x : vec_2 D.n ℂ) : ∃ p : Fin r → Fin 3 → ℂ, x = ∑ σ, fin_enum_to_poly_ring e σ (p σ) := ⟨fun σ a => e.repr x (σ, a),
  (e.sum_repr x).symm.trans ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun _ _ => Fin.sum_univ_three _))⟩
variable (h : descent_approximation_framework e)
include h
theorem double_adjoint_weight_sum (σ i j) : ad D.L ℂ (e (σ, 1)) *ᵥ ad D.L ℂ (e i) *ᵥ e j = (wt σ i + wt σ j) • ad D.L ℂ (e i) *ᵥ e j := by
  have := congrArg (· *ᵥ e j) (ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (e (σ, 1)) (e i))
  simp only [h σ, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul] at this
  rw [add_smul]
  exact (eq_sub_iff_add_eq.1 this).symm
theorem k_leq_R_bound (n : σ ≠ τ) (a b : Fin 3) : ad D.L ℂ (e (σ, a)) *ᵥ e (τ, b) = 0 := by
  rcases eq_or_ne a 1 with rfl | p
  · rw [h, wt_vanishes_off_diagonal n, zero_smul]
  rcases eq_or_ne b 1 with rfl | q
  · rw [ad_antisymmetric_simultaneous_diagonalization_lie, h, wt_vanishes_off_diagonal n.symm, zero_smul, neg_zero]
  refine e.forall_coord_eq_zero_iff.1 fun k => ?_
  rcases eq_or_ne σ k.1 with rfl | s
  · exact eigenvector_coord_zero e (h τ) (double_adjoint_weight_sum h τ _ _) (by rw [wt_vanishes_off_diagonal n.symm, wt_vanishes_off_diagonal (i := (k.1, a)) n.symm, wt_eq, zero_add]; exact (nz q).symm)
  · exact eigenvector_coord_zero e (h σ) (double_adjoint_weight_sum h σ _ _) (by rw [wt_vanishes_off_diagonal s, wt_vanishes_off_diagonal (i := (τ, b)) n, wt_eq, add_zero]; exact (nz p).symm)
theorem tor (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) : (∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0) ∧
    ∀ σ a, ad D.L ℂ w *ᵥ e (σ, a) = (e.repr w (σ, 1) * (1 - (a.1 : ℂ))) • e (σ, a) := by
  have a : ∀ k : _ × _, k.2 ≠ 1 → e.repr w k = 0 := fun k n =>
    eigenvector_coord_zero e (h k.1) ((z _).trans (zero_smul ℂ w).symm) ((wt_eq k.1 k.2).trans_ne (nz n))
  refine ⟨a, fun σ b => ?_⟩
  conv_lhs => rw [← e.sum_repr w, ad_finset_sum, sum_mulVec]
  rw [Finset.sum_eq_single (σ, 1) (fun k _ n => ?_) (by simp), ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, h, wt_eq, smul_smul]
  rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]
  rcases eq_or_ne k.2 1 with q | q
  · exact smul_eq_zero_of_right _ (k_leq_R_bound h (fun s => n (Prod.ext s q)) k.2 b)
  · exact smul_eq_zero_of_left (a k q) _
theorem tor_eigenvector_unique (z : ∀ σ, ad D.L ℂ (e (σ, 1)) *ᵥ w = 0) (q : ∀ τ, σ ≠ τ → ad D.L ℂ w *ᵥ e (τ, 0) = 0) :
    w = e.repr w (σ, 1) • e (σ, 1) := one_2 e fun ⟨τ, a⟩ n => by
  rcases eq_or_ne a 1 with rfl | p
  · simpa [e.ne_zero] using ((tor h z).2 τ 0).symm.trans (q τ fun s => n (by rw [s]))
  · exact (tor h z).1 _ p
theorem adjoint_bracket_closure : ∃ c : Fin r → ℂ, ∀ p q : Fin r → Fin 3 → ℂ,
    ad D.L ℂ (∑ σ, fin_enum_to_poly_ring e σ (p σ)) *ᵥ ∑ σ, fin_enum_to_poly_ring e σ (q σ) = ∑ σ, fin_enum_to_poly_ring e σ (commutator_x (c σ) (p σ) (q σ)) := by
  choose c hc using fun σ => (⟨_, tor_eigenvector_unique h (fun τ => by
      rw [double_adjoint_weight_sum h]
      rcases eq_or_ne τ σ with rfl | n
      · rw [wt_eq, wt_eq]; norm_num
      · rw [wt_vanishes_off_diagonal n, wt_vanishes_off_diagonal n, add_zero, zero_smul]) fun τ n => by
      rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, k_leq_R_bound h n, k_leq_R_bound h n, mulVec_zero, mulVec_zero, sub_zero]⟩ :
    ∃ c : ℂ, ad D.L ℂ (e (σ, 0)) *ᵥ e (σ, 2) = c • e (σ, 1))
  refine ⟨c, fun p q => ?_⟩
  rw [ad_finset_sum, sum_mulVec]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have a : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 0) = e (σ, 0) := by rw [h, wt_eq]; simp
  have b : ad D.L ℂ (e (σ, 1)) *ᵥ e (σ, 2) = -e (σ, 2) := by rw [h, wt_eq]; norm_num
  rw [mulVec_sum, Finset.sum_eq_single σ (fun τ _ n => by
    simp only [fin_enum_to_poly_ring, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, k_leq_R_bound h n.symm, smul_zero, add_zero]) (by simp)]
  simp only [fin_enum_to_poly_ring, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, ad_self_zero, a, b, hc, commutator_x, cons_val,
    ad_antisymmetric_simultaneous_diagonalization_lie (e (σ, 0)) (e (σ, 1)), ad_antisymmetric_simultaneous_diagonalization_lie (e (σ, 2)) (e (σ, 1)), ad_antisymmetric_simultaneous_diagonalization_lie (e (σ, 2)) (e (σ, 0))]
  module
theorem jacobi_identity_triple (x u v : vec_2 D.n ℂ) : ad D.L ℂ x *ᵥ ad D.L ℂ (ad D.L ℂ x *ᵥ u) *ᵥ ad D.L ℂ x *ᵥ v = 0 := by
  obtain ⟨c, hc⟩ := adjoint_bracket_closure h
  obtain ⟨x, rfl⟩ := existence_of_valid_Q_relation_factorization_and_transfer_3 (e := e) x
  obtain ⟨u, rfl⟩ := existence_of_valid_Q_relation_factorization_and_transfer_3 (e := e) u
  obtain ⟨v, rfl⟩ := existence_of_valid_Q_relation_factorization_and_transfer_3 (e := e) v
  rw [hc, hc, hc, hc]
  exact Finset.sum_eq_zero fun σ _ => by simp only [fin_enum_to_poly_ring, commutator_x, cons_val]; module
theorem central_element_exists (a : Fin r → ℂ) : ∃ Ω : sq_matrix D.n ℂ, (∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) ∧ ∀ i, Ω *ᵥ e i = a i.1 • e i := by
  obtain ⟨c, hc⟩ := adjoint_bracket_closure h
  obtain ⟨Ω, q⟩ : ∃ Ω : sq_matrix D.n ℂ, ∀ i, Ω *ᵥ e i = a i.1 • e i := ⟨LinearMap.toMatrix' (e.constr ℂ fun i => a i.1 • e i),
    fun i => (LinearMap.toMatrix'_mulVec _ _).trans (e.constr_basis ℂ _ i)⟩
  have s : ∀ p : Fin r → Fin 3 → ℂ, Ω *ᵥ ∑ σ, fin_enum_to_poly_ring e σ (p σ) = ∑ σ, fin_enum_to_poly_ring e σ (a σ • p σ) := fun p => by
    simp only [mulVec_sum, fin_enum_to_poly_ring, mulVec_add, mulVec_smul, q, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨Ω, fun x => ext_iff_mulVec.2 fun y => ?_, q⟩
  obtain ⟨x, rfl⟩ := existence_of_valid_Q_relation_factorization_and_transfer_3 (e := e) x
  obtain ⟨y, rfl⟩ := existence_of_valid_Q_relation_factorization_and_transfer_3 (e := e) y
  rw [← mulVec_mulVec, ← mulVec_mulVec, hc, s, s, hc]
  exact Finset.sum_congr rfl fun σ _ => by simp only [fin_enum_to_poly_ring, commutator_x, cons_val, Pi.smul_apply, smul_eq_mul]; module
theorem central_element_eigenvector {Ω : sq_matrix D.n ℂ} (c : ∀ x, Ω * ad D.L ℂ x = ad D.L ℂ x * Ω) (i : Fin r × Fin 3) :
    Ω *ᵥ e i = e.repr (Ω *ᵥ e (i.1, 1)) (i.1, 1) • e i := by
  obtain ⟨σ, a⟩ := i
  have k : ∀ x y, ad D.L ℂ (Ω *ᵥ x) *ᵥ y = Ω *ᵥ ad D.L ℂ x *ᵥ y := fun x y => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← c, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie x, mulVec_neg]
  have z : ∀ τ, ad D.L ℂ (e (τ, 1)) *ᵥ Ω *ᵥ e (σ, 1) = 0 := fun τ => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, k, h]; simp [wt]
  rcases eq_or_ne a 1 with rfl | n
  · exact tor_eigenvector_unique h z fun τ q => by rw [k, k_leq_R_bound h q, mulVec_zero]
  have := (tor h z).2 σ a
  rw [k, h, wt_eq, mulVec_smul, mul_comm, mul_smul] at this
  exact smul_right_injective _ (nz n) this
theorem group_element_eigenvalue {g : sq_matrix D.n ℂ} (a : parabolic_automorphism_structure D.L g) (f : ∀ σ, g *ᵥ e (σ, 1) = e (σ, 1)) (i : Fin r × Fin 3) : ∃ l : ℂ, g *ᵥ e i = l • e i := by
  obtain ⟨σ, b⟩ := i
  rcases eq_or_ne b 1 with rfl | n
  · exact ⟨1, (f σ).trans (one_smul _ _).symm⟩
  refine ⟨_, one_2 e fun ⟨τ, c⟩ q => eigenvector_coord_zero e (h σ) (μ := 1 - (b.1 : ℂ)) (by rw [← f σ, ← a.commutator_x, h, wt_eq, mulVec_smul]) ?_⟩
  rcases eq_or_ne σ τ with rfl | s
  · exact fun z => q (Prod.ext rfl (Fin.ext (Nat.cast_injective (sub_right_injective ((wt_eq _ _).symm.trans z)))))
  · exact (wt_vanishes_off_diagonal s).trans_ne (nz n).symm

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.fixed_weight_structure
