import Proofs.weight_space_embedding
import Proofs.integer_eigenvector_existence
import Proofs.lie_algebra_adjoint_maps

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.weight_space_embedding
open almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A almost_complex_lattice_automorphic.L Complex Submodule almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors almost_complex_lattice_automorphic.valuation_frobenius_approximation.eigenbasis_diagonalization_2
variable {F G : Sc} {R : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ} {𝔱 U : nat_le_mul_class D.n}

theorem bounded_power_scalar_mul (g : fast_growing_structure F) (r : sc_property F) (sc : sc_nilpotent_element_property F) (sl : bounded_by_s_class R D.L) (st : bounded_sum_inductive R 𝔱) (o : derivations_valuations_frobenius.One D 𝔱) :
    ∃ ρ : derivations_valuations_frobenius.triangular_group_structure D 𝔱, ∀ i, vector_weight_support (F (F R)) (ρ.e i) := by
  obtain ⟨ρ⟩ := derivations_valuations_frobenius.existence_of_special_roots_instance D 𝔱 o
  have a := o.1.2.1
  have t1 : ∀ h ∈ cons_bit 𝔱, ∀ j, ρ.e.repr h j ≠ 0 → j.2 = 1 := fun h m j d => by
    have := co_gaussian_formula ρ.e (f := B D.L (ρ.e (j.1, 1))) (ρ.wt j.1) (l := 0) ((bilinear_form_vanishes_on_special_set a (ρ.tor _) m).trans (zero_smul _ _).symm) d
    rw [if_pos rfl, sub_eq_zero] at this
    exact Fin.ext (by exact_mod_cast this.symm)
  have t2 : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ vector_weight_support (F (F R)) (s • ρ.e i) ∧ (i.2 = 1 → s = 1) := by
    rintro ⟨σ, k⟩
    obtain rfl | n := eq_or_ne k 1
    · have := sc D R 𝔱 sl st (d_fixes_t a).ge _ (smul_mem _ I (ρ.tor σ)) (by
        rw [ad_smul_linear_bilinear_symplectic_bounds, smul_pow, I_pow_three, neg_smul]
        refine congrArg (-(I • ·)) (mulvec_extensionality ρ.e fun i => ?_)
        rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        simp only [ρ.wt, mulVec_smul, smul_smul]
        refine congrArg (· • _) ?_
        obtain ⟨τ, k⟩ := i
        split_ifs
        · fin_cases k <;> norm_num
        · simp)
      refine ⟨1, one_ne_zero, fun j => ?_, fun _ => rfl⟩
      have u := height_mul_basis_existence_decomposition g (f_preserves_bound g sl.1) (K.P.root_of_power_implies_root (z := -I) (f_preserves_bound g sl.1) 1 (by omega)
        (by rw [Nat.cast_one, one_mul, Even.neg_pow (by decide), I_pow_four])) (this j)
      rwa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I, neg_neg] at u
    · obtain ⟨s, s0, s1⟩ := row_update_single r sl o.1 st (x := ρ.e (σ, k)) (fun m => n (t1 _ m (σ, k) (by simp))) fun h m =>
        (mem_span_singleton.1 (eval_in_V_pow ρ.e (W := (span ℂ {ρ.e (σ, k)}).comap ((B D.L).flip (ρ.e (σ, k)))) fun j d => by
          rw [show j = (j.1, 1) from Prod.ext rfl (t1 h m j d)]
          exact mem_span_singleton.2 ⟨_, (ρ.wt _ _).symm⟩)).imp fun _ => Eq.symm
      exact ⟨s, s0, s1.mono (r_le_f_r g _), fun z => (n z).elim⟩
  choose s s0 s1 s2 using t2
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (Fin ρ.r × Fin 3) ℂ (vec_2 D.n ℂ), ∀ i, e i = s i • ρ.e i :=
    ⟨ρ.e.unitsSMul fun i => Units.mk0 (s i) (s0 i), fun i => Module.Basis.unitsSMul_apply i⟩
  have e1 : ∀ σ, e (σ, 1) = ρ.e (σ, 1) := fun σ => by rw [he, s2 _ rfl, one_smul]
  simp only [← he] at s1
  exact ⟨⟨ρ.r, e, fun i j => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((s1 i j).imp fun P p => ⟨p.1, p.2.2.2⟩),
    fun σ => e1 σ ▸ ρ.tor σ, fun σ i => by rw [e1, he, mulVec_smul, ρ.wt, smul_comm], ρ.ω, ρ.a,
    ⟨ρ.exists_commute.1, ρ.exists_commute.2.1, fun i => by rw [he, mulVec_smul, ρ.exists_commute.2.2, smul_comm]⟩, ρ.J, by simp only [e1]; exact ρ.specialized_chart_implication⟩, s1⟩

theorem cons_zero_extend (g : separable_property F G) (r : sc_property F) (sc : sc_nilpotent_element_property F) : one_implies_rho G := fun D 𝔱 R sd st o => by
  obtain ⟨ρ, s⟩ := bounded_power_scalar_mul g.1 r sc ⟨sd.1, sd.2.1⟩ st o
  obtain ⟨ω, a, w, c⟩ := alternating_bilinear_form_siegel_parabolic_covering g.1 (iterate_preserves_bound g.1 sd.1 2) (sd.2.1.1.trans (up g.1 R 0 2)) ρ s
  exact ⟨{ ρ with ω := ω, a := a, exists_commute := c }, fun i => (s i).mono (g.iterate_le_g_r R 2), w.mono (g.iterate_le_g_r R 5)⟩
end fast_growing_bounds_algebraic.basis_existence_decomposition.weight_space_embedding
