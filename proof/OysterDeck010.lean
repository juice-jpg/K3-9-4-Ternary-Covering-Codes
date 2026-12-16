import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck010OKc1440 : Span terminate 1440 1464:=spanProof terminate 1440 24 (by decide +kernel)
theorem OysterDeck010OKc1464 : Span terminate 1464 1488:=spanProof terminate 1464 24 (by decide +kernel)
theorem OysterDeck010OKc1488 : Span terminate 1488 1512:=spanProof terminate 1488 24 (by decide +kernel)
theorem OysterDeck010OKc1512 : Span terminate 1512 1536:=spanProof terminate 1512 24 (by decide +kernel)
theorem OysterDeck010OKc1536 : Span terminate 1536 1560:=spanProof terminate 1536 24 (by decide +kernel)
theorem OysterDeck010OKc1560 : Span terminate 1560 1584:=spanProof terminate 1560 24 (by decide +kernel)
theorem OysterDeck010OK : Span terminate 1440 1584:=(spanJoin (spanJoin OysterDeck010OKc1440 (spanJoin OysterDeck010OKc1464 OysterDeck010OKc1488)) (spanJoin OysterDeck010OKc1512 (spanJoin OysterDeck010OKc1536 OysterDeck010OKc1560)))
end K3.Oyster
