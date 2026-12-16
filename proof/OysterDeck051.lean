import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck051OKc7344 : Span terminate 7344 7368:=spanProof terminate 7344 24 (by decide +kernel)
theorem OysterDeck051OKc7368 : Span terminate 7368 7392:=spanProof terminate 7368 24 (by decide +kernel)
theorem OysterDeck051OKc7392 : Span terminate 7392 7416:=spanProof terminate 7392 24 (by decide +kernel)
theorem OysterDeck051OKc7416 : Span terminate 7416 7440:=spanProof terminate 7416 24 (by decide +kernel)
theorem OysterDeck051OKc7440 : Span terminate 7440 7464:=spanProof terminate 7440 24 (by decide +kernel)
theorem OysterDeck051OKc7464 : Span terminate 7464 7488:=spanProof terminate 7464 24 (by decide +kernel)
theorem OysterDeck051OK : Span terminate 7344 7488:=(spanJoin (spanJoin OysterDeck051OKc7344 (spanJoin OysterDeck051OKc7368 OysterDeck051OKc7392)) (spanJoin OysterDeck051OKc7416 (spanJoin OysterDeck051OKc7440 OysterDeck051OKc7464)))
end K3.Oyster
