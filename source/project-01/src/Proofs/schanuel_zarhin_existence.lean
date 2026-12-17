import Proofs.theta_abelian_heights
import Proofs.integral_closure_analytic
import Proofs.field_embedding_automorphism
import Proofs.galois_descent_lattice
set_option autoImplicit false

namespace theta_abelian_variety_heights.P
open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K
theorem polynomial_data_structure.unit_graph_submodule {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (perm_cond_apply : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w)) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) integral_closure_of_integers_in_algebraic_closure), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (katznelson_vanishing_condition (e.comp (algebraMap integral_closure_of_integers_in_algebraic_closure algebraic_closure_Q_galois_stabilizer_arithmetic)) S P ↔ ∃ z ∈ (Set.univ : Set (Fin g → ℂ)), ∀ j, ∃ c : ℂ, P j = c • f j z) := by
  obtain ⟨n, Λ', F, le, T⟩ := B.proj_comp_distrib
  obtain ⟨⟨C, cp, hC⟩, de⟩ := polynomial_data_structure.lattice_span B.lattice_span.2
  have and_of_pred : ∀ j, AnalyticOnNhd ℂ (f j) Set.univ := fun j => analytic_on_nhd_of_differentiable isOpen_univ (d j).differentiableOn
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  have co : multi_cone_structure (J := Unit) (ι := fun _ => Fin n) Set.univ fun _ => F := ⟨isOpen_univ, isPreconnected_univ, fun _ => analytic_on_nhd_of_differentiable isOpen_univ T.diff.differentiableOn, fun z _ _ => T.ne z,
    ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun _ => pr z w h.2⟩⟩, fun z _ t h => (h ()).elim fun c q => T.injective_linear_preserves_rank z t c q⟩
  obtain ⟨S, hS⟩ := co.finite_polynomial_characterization_with_compactness and_of_pred (fun z _ => ne z) ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun j => by
    have := perm_cond_apply _ h.2 w j
    rwa [add_sub_cancel] at this, fun _ => pr z w h.2⟩⟩
  exact katznelson_vanishing_condition.adjoin_algebraic_of_algebraically_independent and_of_pred (fun z _ => ne z) hS e (T := {z | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ}) (Set.subset_univ _)
    (fun φ a h z _ => congrFun ((continuousOn_univ.1 a.continuousOn).ext_on de continuous_const h) z) fun z ⟨n, a, b⟩ => al z n a b

theorem polynomial_data_structure.conj {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (perm_cond_apply : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w))
    (σ : ℂ →+* ℂ) (s : σ.comp e = e) (z : Fin g → ℂ) : ∃ w, ∀ j, ∃ c : ℂ, (fun i => σ (f j z i)) = c • f j w := by
  obtain ⟨S, hS⟩ := polynomial_data_structure.unit_graph_submodule B e d ne perm_cond_apply al
  have k := (katznelson_vanishing_condition.map σ).2 ((hS (fun j => f j z) (ne z)).2 ⟨z, trivial, fun j => ⟨1, (one_smul _ _).symm⟩⟩)
  rw [← RingHom.comp_assoc, s] at k
  exact ((hS _ fun j o => ne z j (funext fun i => (map_eq_zero σ).1 (congrFun o i))).1 k).imp fun _ h => h.2

theorem adjoin_algebraic_of_algebraically_independent : theta_abelian_variety_heights.master_axioms := by
  intro g G _ e Λ u B I I' h_infinite_place h_inj_2 H H' ϑ threshold_val y t t' ne hy inj al z a m
  have perm_cond_apply : ∀ l ∈ Λ, ∀ z, (∃ c : ℂ, ϑ (z + l) = c • ϑ z) ∧ ∃ c : ℂ, threshold_val (z + l) = c • threshold_val z := fun l q z =>
    ⟨(t.affine_transform l q).elim fun _ h => ⟨_, h.2 z⟩, (t'.affine_transform l q).elim fun _ h => ⟨_, h.2 z⟩⟩
  have theta_function_term_theta_series_analytic_framework : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → (∃ (c : ℂ) (w : I → Q), ϑ z = c • (e ∘ w)) ∧ ∃ (c : ℂ) (w : I' → Q), threshold_val z = c • (e ∘ w) := fun z n p q =>
    ⟨(B.tor z n p q).elim fun a h => (hy z a h).imp fun _ r => ⟨y a, r⟩, al z n p q⟩
  obtain ⟨c₀, h₀⟩ := hy z a m
  refine polynomial_data_structure.ratio_in_field (fun x h => ring_automorphism_lifting.K.fixed_point_in_subfield 1 e.fieldRange h) (ne z).2 fun σ s => ?_
  obtain ⟨w, h⟩ := @polynomial_data_structure.conj g G Bool _ _ (@Bool.rec (fun _ => Type) I I') (@Bool.rec (fun b => Fintype (@Bool.rec (fun _ => Type) I I' b)) h_infinite_place h_inj_2) Λ u B e
    (@Bool.rec (fun b => (Fin g → ℂ) → @Bool.rec (fun _ => Type) I I' b → ℂ) ϑ threshold_val) (Bool.forall_bool.2 ⟨t.diff, t'.diff⟩) (fun z => Bool.forall_bool.2 (ne z))
    (fun l q z => Bool.forall_bool.2 (perm_cond_apply l q z)) (fun z n p q => Bool.forall_bool.2 (theta_function_term_theta_series_analytic_framework z n p q)) σ s z
  obtain ⟨c, p⟩ : ∃ c : ℂ, (fun i => σ (ϑ z i)) = c • ϑ w := h false
  obtain ⟨c', p'⟩ : ∃ c : ℂ, (fun i => σ (threshold_val z i)) = c • threshold_val w := h true
  obtain ⟨c'', q⟩ := (perm_cond_apply _ (neg_mem (inj z w _ (polynomial_data_structure.lift_2 s (ne z).1 h₀ p))) z).2
  rw [neg_sub, add_sub_cancel] at q
  exact ⟨c' * c'', p'.trans (by rw [q, smul_smul])⟩
end theta_abelian_variety_heights.P
