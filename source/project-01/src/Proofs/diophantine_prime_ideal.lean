import Proofs.diophantine_axiom_framework
import Proofs.transcendence_degree_derivations_2

namespace ideal_saturation_main_theorems

theorem diophantine_hypotheses_implies_prime_ideal_determination : diophantine_hypotheses → prime_ideal_determined_by_derivations := by
  intro _ N n k E _ _ _ _ P x D p h hx li f hf
  exact diophantine_approximation_and_covering.from_avg P x D (fun K _ _ y a b => (h K (algebraMap k K) y ⟨a, b⟩).imp fun w q v m => q.2.ge m) hx li f hf

end ideal_saturation_main_theorems
