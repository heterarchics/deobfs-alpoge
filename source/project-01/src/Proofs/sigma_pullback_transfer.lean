import Proofs.injective_encoding_instances

set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.interleave_and_sigma_pullback
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.construction_data_bounded_families_cusp_forms.has_injective_code Primrec
theorem interleave_even_index_interleave_and_sigma_pullback (t u : ℕ → ℂ) (n : ℕ) : matrix_patch t u (2 * n) = t n := by rw [matrix_patch, if_pos (by omega), Nat.mul_div_cancel_left n two_pos]
theorem interleave_odd_eq_second (t u : ℕ → ℂ) (n : ℕ) : matrix_patch t u (2 * n + 1) = u n := by rw [matrix_patch, if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
theorem primrec_double : Primrec fun n : ℕ => 2 * n := nat_mul.comp (const 2) .id
theorem hensel_lemma_uniqueness (L : godel_structure) {p q : ℕ → ℕ} (hp : Primrec p) (hq : Primrec q) : L.G fun k t => t (p k) = t (q k) := by
  have := L.all _ (fun _ => 0) (L.multi_poly_index_map _ id (fun k n => if n = 0 then 2 * p k else if n = 1 then 2 * q k else 2 * 0 + 1) L.add .id
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (primrec_double.comp (hp.comp fst)) (Primrec.ite (Primrec.eq.comp snd (const 1)) (primrec_double.comp (hq.comp fst)) (const _))).to₂) (const 0)
  refine (show _ = _ from funext₂ fun k t => propext ?_).subst (motive := L.G) this
  show (∀ u : ℕ → ℂ, _ → matrix_patch t u (2 * p k) = matrix_patch t u (2 * q k) + matrix_patch t u (2 * 0 + 1)) ↔ _
  simp only [interleave_even_index_interleave_and_sigma_pullback, interleave_odd_eq_second]
  exact ⟨fun h => (h 0 fun _ _ => rfl).trans (add_zero _), fun h u z => by rw [z 0 le_rfl, add_zero, h]⟩
section
variable {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} (h : homogeneous_injective_system Γ Δ σ) (ι : Γ.α → Type) [∀ a, has_injective_code (ι a)]
include h
theorem sigma_transfer : homogeneous_injective_system (Γ.element_family_pullback_morphism ι) (Δ.element_family_pullback_morphism fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ := by
  obtain ⟨e, ⟨g, poly_grade, hg⟩, v, option_elim_selector, ratio_le_sum_cross⟩ := h
  refine ⟨e, ⟨g, poly_grade, fun z => hg z.1⟩, fun k n => if n % 2 = 0 then 2 * v k (n / 2) else n, (Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
    (primrec_double.comp (option_elim_selector.comp fst (nat_div.comp snd (const 2)))) snd).to₂, fun z => funext fun n => ?_⟩
  show matrix_patch (Γ.arr (σ z.1)) _ n = matrix_patch (Δ.arr z.1) _ (if n % 2 = 0 then 2 * v (Δ.enc z.1) (n / 2) else n)
  by_cases c : n % 2 = 0
  · rw [if_pos c, interleave_even_index_interleave_and_sigma_pullback, matrix_patch, if_pos c, ratio_le_sum_cross]
    rfl
  · rw [if_neg c, matrix_patch, matrix_patch, if_neg c, if_neg c]
theorem sigma_pullback_interleave_and_sigma_pullback_2 {P : Γ.α → Prop} (p : formula_in_context Γ P) : formula_in_context Δ fun b => P (σ b) := by
  obtain ⟨e, ⟨g, poly_grade, hg⟩, v, option_elim_selector, ratio_le_sum_cross⟩ := h
  obtain ⟨P', a, b⟩ := p
  exact ⟨_, Δ.L.multi_poly_index_map P' g v (e.symm.subst (motive := fun L : godel_structure => L.G P') a) poly_grade option_elim_selector, fun x => (b _).trans (congrArg₂ P' (hg x) (ratio_le_sum_cross x)).to_iff⟩
theorem sigma_pullback_interleave_and_sigma_pullback_3 {F : Γ.α → ℂ} (p : bounded_degree_condition_witness_weighted_valuation Γ F) : bounded_degree_condition_witness_weighted_valuation Δ fun b => F (σ b) := sigma_pullback_interleave_and_sigma_pullback_2 (sigma_transfer h fun _ => Unit) p
theorem sigma_pullback_interleave_and_sigma_pullback_4 {v : ∀ a, ι a} (p : flatness_data Γ v) : flatness_data Δ fun b => v (σ b) :=
  let ⟨_, ⟨g, poly_grade, hg⟩, _⟩ := h
  let ⟨f, pf, hf⟩ := p
  ⟨fun n => f (g n), pf.comp poly_grade, fun b => (hf _).trans (congrArg f (hg b))⟩
end
theorem additive_spec_hom_left_component : morphism_closure_axioms := by
  intro Γ ι _
  refine ⟨⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨fun n => n.unpair.1, fst.comp unpair, fun z => (congrArg Prod.fst (Nat.unpair_pair _ _)).symm⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => 2 * n, (primrec_double.comp snd).to₂, fun z => funext fun n => (interleave_even_index_interleave_and_sigma_pullback _ _ n).symm⟩,
    ⟨fun n => n.unpair.2, snd.comp unpair, fun z => (congrArg Prod.snd (Nat.unpair_pair _ _)).symm⟩,
    ⟨_, hensel_lemma_uniqueness Γ.L (p := fun _ => 2 * 0 + 1) (q := fun k => 2 * (2 * k.unpair.2 + 1)) (const _) (primrec_double.comp (succ.comp (primrec_double.comp (snd.comp unpair)))), fun z => ?_⟩,
    fun Δ σ h => ⟨fun Θ τ h' => ⟨h'.1.trans h.1, sigma_pullback_interleave_and_sigma_pullback_4 h' _ h.2.1, ?_⟩, fun v p => ⟨h.1, ?_, h.2.2⟩, sigma_transfer h ι, fun P => sigma_pullback_interleave_and_sigma_pullback_2 h, fun F => sigma_pullback_interleave_and_sigma_pullback_3 h, ?_, ?_,
      fun v => sigma_pullback_interleave_and_sigma_pullback_4 h ι, fun P ⟨⟨N, a, b⟩, c⟩ => ⟨⟨_, sigma_pullback_interleave_and_sigma_pullback_4 h _ a, fun x => b _⟩, sigma_pullback_interleave_and_sigma_pullback_3 (sigma_transfer h ι) c⟩⟩⟩
  · simp only [interleave_even_index_interleave_and_sigma_pullback, interleave_odd_eq_second, Nat.unpair_pair]
    exact Eq.congr (inj.extend_apply z.2 0 ()).symm (inj.extend_apply z.1.1.2 0 z.1.2).symm
  · obtain ⟨v, option_elim_selector, ratio_le_sum_cross⟩ := h.2.2
    obtain ⟨-, ⟨g, poly_grade, hg⟩, w, power_sum_product_bound, hw⟩ := h'
    exact ⟨fun k n => w k (v (g k) n), (power_sum_product_bound.comp fst (option_elim_selector.comp (poly_grade.comp fst) snd)).to₂, fun b => (ratio_le_sum_cross _).trans (congrArg₂ (fun s k => s ∘ v k) (hw b) (hg b))⟩
  · obtain ⟨g, poly_grade, hg⟩ := h.2.1
    obtain ⟨f, pf, hf⟩ := p
    exact ⟨fun n => (g n).pair (f n), Primrec₂.natPair.comp poly_grade pf, fun b => congrArg₂ Nat.pair (hg b) (hf b)⟩
  · obtain ⟨g, poly_grade, hg⟩ := h.2.1
    exact fun p ⟨q, a, b⟩ => ⟨fun n => q (g n), a.comp poly_grade, fun x => (b _).trans (congrArg q (hg x)).to_iff⟩
  · obtain ⟨g, poly_grade, hg⟩ := h.2.1
    exact fun ⟨b, m, pb, pm, e⟩ => ⟨fun n => b (g n), fun k n => m (g k) n, pb.comp poly_grade, pm.comp₂ (poly_grade.comp fst).to₂ Primrec₂.right, fun x =>
      (hg x).subst (motive := fun k => (∀ i : ι (σ x), cd i < b k) ∧ ∀ n, m k n ↔ ∃ i : ι (σ x), cd i = n) (e _)⟩
end arithmetical_definability.interleave_and_sigma_pullback
