import Proofs.irreducibility_framework
import Proofs.homogeneous_adjoin_repr
set_option autoImplicit false

namespace ideal_saturation_main_theorems
open MvPolynomial derivation_frame_existence
namespace homogeneous_valuation_membership
variable {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) {D : σ → Derivation k K K}

theorem G_composition {z : σ → K} (h : derivation_approximation_framework.tangent_space_structure z D) : derivation_approximation_framework.tangent_space_structure (z ∘ ε) (D ∘ ε) :=
  ⟨h.fg, (isTranscendenceBasis_equiv ε).2 h.tb, fun a b => (h.dual (ε a) (ε b)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)⟩

theorem gt_implies_trivial_gt {m : ℕ} {g : K} (h : derivation_approximation_framework.full_data_transcendence_bounded_freeness D m (fun _ => 1) g) : derivation_approximation_framework.full_data_transcendence_bounded_freeness (D ∘ ε) m (fun _ => 1) g := fun O o => by
  obtain ⟨u, a, b⟩ := h O o
  have e : transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2 (D ∘ ε) (u ∘ ε) = transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2 D u := Matrix.det_submatrix_equiv_self ε (Matrix.of fun a b => D a (u b))
  exact ⟨u ∘ ε, fun i => a _, by rw [e]; exact b⟩

theorem on {N d : ℕ} {J : Type} {G : J → exponential_map_posdef N k} {x : Fin N → K} (hG : ∀ j, (G j).IsHomogeneous d) (h : good_hypothesis G x) : is_pull_family (gen G) (algebraMap k K) x := by
  have le : gen G ≤ RingHom.ker (aeval x : exponential_map_posdef N k →ₐ[k] K) := Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (h.2 _ d (hG j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩)
  exact ⟨h.1, fun f m => le m⟩
end homogeneous_valuation_membership
open homogeneous_valuation_membership

theorem main_implication_chain_5 : auxiliary_data_spectral_sl2_analytic → irreducibility_data → smooth_implies_integrally_closed_ideal_saturation_main_theorems_3 → ratio_subalgebra_smooth → Integral → eventual_homogeneous_representation := by
  intro o _ snoc_extend cs int N n d E R J _ _ _ _ _ G l S x D hG pt a b e γ a0 index_three sum_is_type_fn can
  obtain ⟨e₀, u, u0, hu⟩ := o.reg N E J G (fun _ => d) hG
  have m_theorem : uniform_degree_saturation e₀ (gen (span_2 (RingHom.id E) G)) := hu E (RingHom.id E) u0
  rw [show span_2 (RingHom.id E) G = G from _root_.funext fun j => map_id (G j)] at m_theorem
  refine ⟨e₀, fun k hk g hg => ?_⟩
  have h_tangent_struct : derivation_approximation_framework.tangent_space_structure (Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2)) (D ∘ sqrt_expression_nr n) := by
    have := G_composition (sqrt_expression_nr n) pt.frame
    rwa [show (x ∘ S) ∘ sqrt_expression_nr n = Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2) from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have top : IntermediateField.adjoin E (Set.range (Fin.elim0 : Fin 0 → R) ∪ Set.range fun u : Unit × Fin N => x u.2) = ⊤ :=
    top_le_iff.1 (pt.top.ge.trans (IntermediateField.adjoin.mono _ _ _ (by
      rintro _ ⟨i, rfl⟩
      exact .inr ⟨((), i), rfl⟩)))
  obtain ⟨t, P, hP⟩ := exists_d0_n0_bound (E := E) (x := x) (z := g * aeval x (norm_tuple γ l S) ^ k) (k := b * k) fun l' n0 => by
    have := lift_fraction_ring pt.one pt.top n0
    have s : Algebra.Smooth E (Algebra.adjoin E (Set.range fun i => x i / x l')) := cs N _ d E R J G x l' hG sum_is_type_fn pt.build_monic_poly n0
    have := snoc_extend E (Algebra.adjoin E (Set.range fun i => x i / x l'))
    refine mem_2 _ fun O hO => exists_root_extending_independent_tuple O a0 ?_
    have q := int N n d a b e 0 (a * k) E E R J Empty Unit (algebraMap E R) G γ l S Empty.elim Fin.elim0 (fun _ => x) (D ∘ sqrt_expression_nr n) g hG can
      (fun _ => ⟨on hG pt.build_monic_poly, pt.one⟩) (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) top h_tangent_struct (gt_implies_trivial_gt (sqrt_expression_nr n) hg) O (fun _ => l')
      (fun c => hO _ (Subalgebra.algebraMap_mem _ c)) (fun i => i.elim0) fun _ => ⟨n0, fun j => hO _ (Algebra.subset_adjoin ⟨j, rfl⟩)⟩
    rw [Fintype.prod_unique, ← aeval_def] at q
    rw [mul_div_assoc, pow_mul, ← div_pow, mul_pow, ← pow_mul, mul_comm k a]
    exact q
  obtain ⟨f, f1, f2⟩ := (m_theorem (b * k) (hk.le.trans (Nat.le_mul_of_pos_left k index_three))).2 t P (fun i => (hP i).1) fun i j =>
    (pt.build_monic_poly.2 _ _ (((isHomogeneous_X_pow j t).mul (hP i).1).sub ((isHomogeneous_X_pow i t).mul (hP j).1))).2 (by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, (hP i).2, (hP j).2]
      ring)
  refine ⟨f, f1, ?_⟩
  have z := (pt.build_monic_poly.2 _ _ ((hP l).1.sub ((isHomogeneous_X_pow l t).mul f1))).1 (f2 l)
  rw [map_sub, map_mul, map_pow, aeval_X, (hP l).2, pt.one, one_pow, one_mul, one_mul] at z
  exact (sub_eq_zero.1 z).symm

end ideal_saturation_main_theorems
